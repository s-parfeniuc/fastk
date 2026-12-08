use clap::Parser;
use concurrent_queue::ConcurrentQueue;
use fastk::{
    create_measure_file, graph_name, pin_current_thread, read_binary_csr, unpin_current_thread,
    write_coreness, Args, PinMode,
};
use std::cell::UnsafeCell;
use std::collections::VecDeque;
use std::io::{self, Write};
use std::path::Path;
use std::process::ExitCode;
use std::ptr;
use std::sync::atomic::Ordering::Relaxed;
use std::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};
use std::sync::{atomic::AtomicBool, Arc, Barrier, Mutex};
use std::thread;
use std::time::{Duration, Instant};

#[inline(always)]
fn neighbors_slice<'a>(offsets: &'a [u32], neighbors: &'a [u32], v: usize) -> &'a [u32] {
    let start = offsets[v];
    let end = offsets[v + 1];
    &neighbors[start as usize..end as usize]
}

#[cfg(not(target_pointer_width = "64"))]
compile_error!("Questo modulo richiede un usize a 64 bit (target_pointer_width = 64).");

pub mod estab {

    use std::sync::atomic::AtomicUsize;
    use std::sync::atomic::Ordering;

    pub const SHIFT: usize = 32;

    // estimate: 31 bit value + 1 bit spec flag (MSB of low 32)
    pub const EST_FLAG_MASK: usize = 0x8000_0000; // MSB of low dword
    pub const EST_VALUE_MASK: usize = 0x7FFF_FFFF; // lower 31 bits for estimate value

    // ---------- pack/unpack con stability con segno (i32) ----------
    #[inline(always)]
    pub const fn pack(stability_i32: i32, estimate_raw: u32, spec_enabled: bool) -> usize {
        let mut low = (estimate_raw as usize) & EST_VALUE_MASK;
        if spec_enabled {
            low |= EST_FLAG_MASK;
        }
        (((stability_i32 as u32) as usize) << SHIFT) | (low as usize)
    }

    /// Restituisce la stima numerica reale (senza il bit flag).
    #[inline(always)]
    pub const fn estimate(x: usize) -> u32 {
        (x & EST_VALUE_MASK) as u32
    }

    /// Restituisce true se la speculazione è abilitata (MSB del low dword).
    #[inline(always)]
    pub const fn is_spec_enabled(x: usize) -> bool {
        (x & EST_FLAG_MASK) != 0
    }

    /// Restituisce la stability come i32 (sign-extend 32bit).
    #[inline(always)]
    pub const fn stability(x: usize) -> i32 {
        // sign-extend dei 32 bit alti
        ((x >> SHIFT) as u32) as i32
    }

    /// Decrementa stability di 'delta' se estimate è compresa tra old_est (escluso) e new_est (incluso).
    /// Restituisce Some((prev_word, crossed)) se l'aggiornamento è avvenuto, None altrimenti.
    /// crossed è true se si è passati da stability non negativa a negativa.
    #[inline(always)]
    pub fn fetch_update_stability(
        a: &AtomicUsize,
        delta: i32,
        old_est: u32,
        new_est: u32,
    ) -> Option<(usize, bool)> {
        // closure atomica che modifica stab e, se condizione verificata e flag settata, applica
        // anche il decremento speculativo su estimate (saturating_sub).
        match a.fetch_update(Ordering::SeqCst, Ordering::Relaxed, |cur| {
            let est = self::estimate(cur);
            let spec = self::is_spec_enabled(cur);
            let s = self::stability(cur);

            // la condizione originale: new_est < est && est as i32 + s.min(0) <= old_est as i32
            if new_est < est && (est as i32 + s.min(0)) <= old_est as i32 {
                // calcolo nuovo stability
                let new_stab = s.wrapping_sub(delta);
                // Se lo stab passa da 0 a -1 e spec è abilitata, applico decremento speculativo all'estimate.
                let new_est_val = est;
                Some(self::pack(new_stab, new_est_val, spec))
            } else {
                None
            }
        }) {
            Ok(prev) => {
                let old_stab = self::stability(prev);
                let new_stab = old_stab - delta;
                let crossed = old_stab >= 0 && new_stab < 0;
                Some((prev, crossed))
            }
            Err(_) => None,
        }
    }

    /// Aggiorna estimate a new_est e stability a curr_stab + (new_stab - old_stab).
    /// Restituisce true se la nuova stability è non negativa. Altrimenti restituisce false.
    #[inline(always)]
    pub fn publish_estab(a: &AtomicUsize, new_est: u32, old_stab: i32, new_stab: i32) -> bool {
        let delta = new_stab - old_stab;
        // prima applico la publish atomica (come prima)
        let result = a
            .fetch_update(Ordering::SeqCst, Ordering::Relaxed, |cur| {
                let current_stab = self::stability(cur);
                let next_stab = current_stab + delta;
                let spec_enabled = current_stab == old_stab;
                Some(self::pack(next_stab, new_est, spec_enabled))
            })
            .expect("error in publish_estab");

        // infine il controllo di coerenza originale (se la nuova stability è negativa, bisogna ricalcolare)
        if stability(result) + delta < 0 {
            return false;
        }
        true
    }
}

#[derive(Clone, Copy)]
pub struct State {
    last_update: u16,
}

pub struct InfoStore {
    estimate_stability: Box<[AtomicUsize]>,
    info: UnsafeCell<Box<[(State, u32)]>>,
    num_nodes: usize,
}

impl InfoStore {
    fn new(num_nodes: usize) -> Self {
        let estimate_stability = (0..num_nodes)
            .map(|_| AtomicUsize::new(0))
            .collect::<Vec<_>>()
            .into_boxed_slice();

        let info = (0..num_nodes)
            .map(|_| (State { last_update: 0 }, 0))
            .collect::<Vec<_>>()
            .into_boxed_slice();

        InfoStore {
            estimate_stability,
            info: UnsafeCell::new(info),
            num_nodes,
        }
    }
    #[inline(always)]
    pub fn load_estab(&self, id: usize, ordering: Ordering) -> usize {
        self.estimate_stability[id].load(ordering)
    }

    #[inline(always)]
    pub fn store_estab(&self, id: usize, (estimate, stability): (u32, i32)) {
        self.estimate_stability[id]
            .store(estab::pack(stability, estimate, false), Ordering::Relaxed);
    }

    /// Aggiorna estimate a new_est e stability a curr_stab + (new_stab - old_stab).
    /// Restituisce true se la nuova stability è non negativa. Altrimenti restituisce false, che
    /// significa che la stima appena calcolata non è più affidabile e va ricalcolata.
    #[inline(always)]
    pub fn publish_estab(&self, id: usize, new_est: u32, old_stab: i32, new_stab: i32) -> bool {
        estab::publish_estab(&self.estimate_stability[id], new_est, old_stab, new_stab)
    }

    /// Decrementa stability di 'delta' se estimate è compresa tra old_est (escluso) e new_est (incluso).
    /// Restituisce Some((new_stab, crossed)) se l'aggiornamento è avvenuto, None altrimenti. crossed è true se si è passati da stability non negativa a negativa.
    #[inline(always)]
    pub fn fetch_update_stability(
        &self,
        id: usize,
        delta: i32,
        old_est: u32,
        new_est: u32,
    ) -> Option<(usize, bool)> {
        estab::fetch_update_stability(&self.estimate_stability[id], delta, old_est, new_est)
    }

    #[inline(always)]
    pub unsafe fn info_cell_mut(&self, id: usize) -> *mut (State, u32) {
        // otteniamo &mut Box<[(State,u32)]> da UnsafeCell
        let p_box: *mut Box<[(State, u32)]> = self.info.get();
        // puntatore base all'array
        let base: *mut (State, u32) = (*p_box).as_mut_ptr();
        base.add(id)
    }

    #[inline(always)]
    pub fn set_degree(&self, id: usize, deg: u32) {
        unsafe {
            (*self.info_cell_mut(id)).1 = deg;
        }
    }

    #[inline(always)]
    pub fn set_last_update(&self, id: usize, iter: u16) {
        unsafe {
            (*self.info_cell_mut(id)).0.last_update = iter;
        }
    }

    #[inline(always)]
    pub fn get_last_update(&self, id: usize) -> u16 {
        unsafe { (*self.info_cell_mut(id)).0.last_update }
    }

    /// Restituisce il grado del nodo `id`.
    pub fn degree_of(&self, id: usize) -> u32 {
        unsafe { (*self.info_cell_mut(id)).1 }
    }
}

unsafe impl Send for InfoStore {}
unsafe impl Sync for InfoStore {}

#[derive(Copy, Clone, Debug)]
pub struct BatchBudget {
    pub min_nodes: usize, // soglia di chiusura
    pub max_nodes: usize, // limite duro
    pub max_edges: usize, // limite duro (attivo se len >= min_nodes)
}

pub struct DualLocalPQ {
    queues: [LocalPQ; 2],
    cur: usize,
}

impl DualLocalPQ {
    pub fn new(
        mapper: ExpoSubBuckets,
        shared_pq: Arc<SharedPQ>,
        budget: BatchBudget,
        vgc_enabled: bool,
        vgc_threshold: usize,
    ) -> Self {
        Self {
            queues: [
                LocalPQ::new(
                    mapper,
                    Arc::clone(&shared_pq),
                    budget,
                    vgc_enabled,
                    vgc_threshold,
                ),
                LocalPQ::new(mapper, Arc::clone(&shared_pq), budget, false, vgc_threshold),
            ],
            cur: 0,
        }
    }

    #[inline]
    pub fn current_mut(&mut self) -> &mut LocalPQ {
        &mut self.queues[self.cur]
    }

    #[inline]
    pub fn next_mut(&mut self) -> &mut LocalPQ {
        &mut self.queues[self.cur ^ 1]
    }

    /// Scambia current e next (da chiamare a fine **iterazione**, non di sottoiterazione).
    #[inline]
    pub fn flip(&mut self) {
        self.queues[self.cur ^ 1].vgc_enabled = self.queues[self.cur].vgc_enabled;
        self.queues[self.cur].vgc_enabled = false;
        self.cur ^= 1;
    }

    /// Inserisce un nodo in current o next a seconda di last_update.
    /// Se last_update == iteration, inserisce in next, altrimenti in current.
    #[inline]
    pub fn push_node(
        &mut self,
        level: usize,
        old_prio: usize,
        node: usize,
        edges: usize,
        last_update: u16,
        iteration: u16,
    ) {
        if last_update == iteration {
            self.next_mut().push_node(level, old_prio, node, edges);
        } else {
            self.current_mut().push_node(level, old_prio, node, edges);
        }
    }
}

pub struct LocalPQ {
    pq: Vec<Option<Batch>>,
    mapper: ExpoSubBuckets,
    bitmap: BitHierarchy,
    shared_pq: Arc<SharedPQ>,
    vgc_enabled: bool,
    vgc_threshold: usize,
    vgc_current: usize,
    budget: BatchBudget,
    closed_batches: Vec<(usize, Batch)>,
    current_batch: Batch,
}

impl LocalPQ {
    pub fn new(
        mapper: ExpoSubBuckets,
        shared_pq: Arc<SharedPQ>,
        budget: BatchBudget,
        vgc_enabled: bool,
        vgc_threshold: usize,
    ) -> Self {
        let max_buckets = mapper.total_buckets();
        Self {
            pq: vec![None; max_buckets],
            mapper,
            bitmap: BitHierarchy::new(max_buckets),
            shared_pq,
            vgc_enabled,
            vgc_threshold: vgc_threshold,
            vgc_current: 0,
            closed_batches: Vec::new(),
            budget,
            current_batch: Batch {
                edges: 0,
                nodes: VecDeque::with_capacity(budget.max_nodes),
            },
        }
    }
    pub fn flush(&mut self, cutoff: usize) {
        for (level, batch) in self.closed_batches.drain(..) {
            self.shared_pq.push_batch(level, batch);
        }
        for (level, batch) in self.pq.iter_mut().enumerate() {
            self.bitmap.clear_bucket(level);
            if level > cutoff {
                break;
            }
            if batch.is_some() {
                self.shared_pq.push_batch(level, batch.take().unwrap());
            }
        }
        self.vgc_current = 0;
    }

    #[inline]
    pub fn pop_first(&mut self, prio: usize) -> Option<usize> {
        // controllo se ci sono nodi nell'open batch, altrimenti provo a prenderne uno dalla shared pq
        if let Some(node) = self.current_batch.nodes.pop_front() {
            return Some(node);
        } else {
            if let Some(level) = self.bitmap.first_set_at_most(prio) {
                self.current_batch = self.pq[level].take().unwrap();
                self.bitmap.clear_bucket(level);
            } else {
                self.current_batch = self.shared_pq.pop_batch(prio)?;
            }
        }
        self.current_batch.nodes.pop_front()
    }

    #[inline]
    pub fn pop_node(&mut self, prio: usize) -> Option<usize> {
        // controllo se ci sono nodi nell'open batch, altrimenti provo a prenderne uno dalla shared pq
        if let Some(node) = self.current_batch.nodes.pop_front() {
            return Some(node);
        } else {
            self.current_batch = self.shared_pq.pop_batch(prio)?;
        }
        self.current_batch.nodes.pop_front()
    }

    pub fn push_node(&mut self, prio: usize, old_prio: usize, node: usize, edges: usize) {
        // inserisco direttamente nel current batch se VGC attivo e soglia non superata
        if self.vgc_enabled && self.vgc_current < self.vgc_threshold && prio < old_prio {
            self.current_batch.nodes.push_front(node);
            self.vgc_current += 1;
            return;
        }
        let bucket = self.mapper.map(prio);
        self.bitmap.set_bucket(bucket);
        if self.pq[bucket].is_none() {
            let mut nodes = VecDeque::with_capacity(128);
            nodes.push_back(node);
            self.pq[bucket] = Some(Batch {
                edges: edges,
                nodes,
            });
        } else {
            let open_batch = self.pq[bucket].as_mut().unwrap();
            open_batch.push_node(node, edges);
            if open_batch.should_close(&self.budget) {
                self.closed_batches
                    .push((bucket, self.pq[bucket].take().unwrap()));
            }

            self.bitmap.clear_bucket(bucket);
        }
    }
}

#[inline]
fn ilog2_usize(x: usize) -> usize {
    debug_assert!(x > 0);
    (usize::BITS as usize - 1) - x.leading_zeros() as usize
}

// ===================== MAPPER =====================
#[derive(Debug, Clone, Copy)]
pub struct ExpoSubBuckets {
    base_exact: usize,
    sub_buckets: usize,
    max_level: usize,
    base_log2: usize,
    total_buckets: usize,
}

impl ExpoSubBuckets {
    pub fn new(max_level: usize, base_exact: usize, sub_buckets: usize) -> Self {
        assert!(base_exact >= 1 && sub_buckets >= 1);
        let base_log2 = ilog2_usize(base_exact.next_power_of_two());

        let mut bands_full = 0usize;
        if max_level >= base_exact {
            let mut k = 0usize;
            loop {
                let band_start = base_exact.checked_shl(k as u32).unwrap_or(usize::MAX);
                let band_end_inclusive = base_exact
                    .checked_shl((k as u32) + 1)
                    .unwrap_or(usize::MAX)
                    .saturating_sub(1);
                if band_start > max_level {
                    break;
                }
                if band_end_inclusive <= max_level {
                    bands_full += 1;
                    k += 1;
                    continue;
                }
                break;
            }
        }

        let exact_buckets = (max_level + 1).min(base_exact);
        let full_band_buckets = if max_level >= base_exact {
            bands_full * sub_buckets
        } else {
            0
        };

        let mut partial_band_buckets = 0usize;
        if max_level >= base_exact {
            let k = bands_full;
            let band_start = base_exact.checked_shl(k as u32).unwrap_or(usize::MAX);
            if band_start <= max_level {
                assert!(
                    (base_exact << k) % sub_buckets == 0,
                    "Richiesto: (base_exact << k) % sub_buckets == 0"
                );
                let step = (base_exact << k) / sub_buckets;
                let covered = max_level.saturating_sub(band_start).saturating_add(1);
                partial_band_buckets = (covered + step - 1) / step;
                if partial_band_buckets > sub_buckets {
                    partial_band_buckets = sub_buckets;
                }
            }
        }

        let total_buckets = exact_buckets + full_band_buckets + partial_band_buckets;
        Self {
            base_exact,
            sub_buckets,
            max_level,
            base_log2,
            total_buckets,
        }
    }

    #[inline]
    pub fn total_buckets(&self) -> usize {
        self.total_buckets
    }

    #[inline]
    pub fn map(&self, mut level: usize) -> usize {
        if level > self.max_level {
            level = self.max_level;
        }
        if level < self.base_exact {
            return level;
        }
        let k = ilog2_usize(level) - self.base_log2;
        let band_base_bucket = self.base_exact + k * self.sub_buckets;
        let band_start = self.base_exact << k;
        let step = (self.base_exact << k) / self.sub_buckets;
        let offset = level - band_start;
        let sub = (offset / step).min(self.sub_buckets - 1);
        band_base_bucket + sub
    }

    pub fn bucket_span(&self, bucket: usize) -> (usize, usize) {
        assert!(bucket < self.total_buckets);
        if bucket < self.base_exact {
            return (bucket, bucket);
        }
        let rel = bucket - self.base_exact;
        let k = rel / self.sub_buckets;
        let sub = rel % self.sub_buckets;
        let band_start = self.base_exact << k;
        let step = (self.base_exact << k) / self.sub_buckets;
        let lo = band_start + sub * step;
        let hi = lo + step - 1;
        (lo.min(self.max_level), hi.min(self.max_level))
    }
}

// ===================== DATI E PQ =====================
#[derive(Debug, Clone)]
pub struct Batch {
    pub edges: usize,
    pub nodes: VecDeque<usize>,
}

impl Batch {
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub fn push_node(&mut self, node: usize, edges: usize) {
        self.nodes.push_back(node);
        self.edges += edges;
    }

    #[inline]
    pub fn should_close(&self, budget: &BatchBudget) -> bool {
        if self.len() >= budget.max_nodes {
            return true;
        }
        if self.len() >= budget.min_nodes && self.edges >= budget.max_edges {
            return true;
        }
        false
    }
}

struct BucketMeta {
    queue: AtomicPtr<ConcurrentQueue<Batch>>,
    count: AtomicUsize,
}
impl BucketMeta {
    fn new() -> Self {
        Self {
            queue: AtomicPtr::new(std::ptr::null_mut()),
            count: AtomicUsize::new(0),
        }
    }
    #[inline]
    fn queue_or_init(&self) -> &ConcurrentQueue<Batch> {
        let mut p = self.queue.load(Ordering::Relaxed);
        if p.is_null() {
            let boxed = Box::new(ConcurrentQueue::<Batch>::unbounded());
            let raw = Box::into_raw(boxed);
            match self.queue.compare_exchange(
                ptr::null_mut(),
                raw,
                Ordering::AcqRel,
                Ordering::Relaxed,
            ) {
                Ok(_) => p = raw,
                Err(existing) => unsafe {
                    drop(Box::from_raw(raw));
                    p = existing;
                },
            }
        }
        unsafe { &*p }
    }
}

struct BitHierarchy {
    level_bits: Vec<Vec<AtomicUsize>>, // usare usize per or/and 64-bit portable
}
impl BitHierarchy {
    fn new(n_buckets: usize) -> Self {
        assert!(n_buckets > 0);
        let mut level_bits: Vec<Vec<AtomicUsize>> = Vec::new();
        let mut words = (n_buckets + 63) / 64;
        let mut v = Vec::new();
        for _ in 0..words {
            v.push(AtomicUsize::new(0));
        }
        level_bits.push(v);
        while words > 1 {
            words = (words + 63) / 64;
            let mut v = Vec::new();
            for _ in 0..words {
                v.push(AtomicUsize::new(0));
            }
            level_bits.push(v);
        }
        Self { level_bits }
    }
    #[inline]
    fn levels(&self) -> usize {
        self.level_bits.len()
    }
    #[inline]
    fn set_bucket(&self, idx: usize) {
        let mut word_idx = idx >> 6;
        let bit = 1usize << (idx & 63);
        let _prev = self.level_bits[0][word_idx].fetch_or(bit, Ordering::Relaxed);
        for lvl in 1..self.levels() {
            let upper_bit = 1usize << (word_idx & 63);
            word_idx >>= 6;
            self.level_bits[lvl][word_idx].fetch_or(upper_bit, Ordering::Relaxed);
        }
    }
    #[inline]
    fn clear_bucket(&self, idx: usize) {
        let mut word_idx = idx >> 6;
        let bit = 1usize << (idx & 63);
        let new_word = self.level_bits[0][word_idx].fetch_and(!bit, Ordering::Relaxed) & !bit;
        if new_word == 0 {
            for lvl in 1..self.levels() {
                let upper_bit = 1usize << (word_idx & 63);
                word_idx >>= 6;
                let new_upper = self.level_bits[lvl][word_idx]
                    .fetch_and(!upper_bit, Ordering::Relaxed)
                    & !upper_bit;
                if new_upper != 0 {
                    break;
                }
            }
        }
    }

    #[inline]
    fn first_set_at_most(&self, cutoff: usize) -> Option<usize> {
        let mut limit_word_idx = cutoff >> 6;
        let top = self.levels() - 1;
        let mut chosen = vec![0usize; self.levels()];
        for lvl in (0..=top).rev() {
            let words = &self.level_bits[lvl];
            if words.is_empty() {
                return None;
            }
            let max_w = words.len().saturating_sub(1);
            let lim = limit_word_idx.min(max_w);
            let mut found = None;
            for wi in 0..=lim {
                let w = words[wi].load(Ordering::Relaxed);
                if w != 0 {
                    let b = w.trailing_zeros() as usize;
                    chosen[lvl] = (wi << 6) | b;
                    found = Some(());
                    break;
                }
            }
            if found.is_none() {
                return None;
            }
            limit_word_idx = chosen[lvl];
        }
        let leaf_word_idx = chosen[0] >> 6;
        let bit_in_word = chosen[0] & 63;
        let idx = (leaf_word_idx << 6) | bit_in_word;
        (idx <= cutoff).then_some(idx)
    }
}

pub struct SharedPQ {
    n_buckets: usize,
    buckets: Vec<BucketMeta>,
    bits: BitHierarchy,
    block_counts: Vec<AtomicUsize>,
}
impl SharedPQ {
    pub fn new(n_buckets: usize) -> Self {
        assert!(n_buckets > 0);
        let buckets = (0..n_buckets).map(|_| BucketMeta::new()).collect();
        let bits = BitHierarchy::new(n_buckets);
        let mut vector = Vec::new();
        for _ in 0..(n_buckets + 63) / 64 {
            vector.push(AtomicUsize::new(0));
        }
        let block_counts = vector;
        Self {
            n_buckets,
            buckets,
            bits,
            block_counts,
        }
    }
    #[inline]
    pub fn push_batch(&self, level: usize, batch: Batch) {
        debug_assert!(level < self.n_buckets);
        let q = self.buckets[level].queue_or_init();
        q.push(batch).expect("unbounded queue push");
        let old = self.buckets[level].count.fetch_add(1, Ordering::Relaxed);
        let block_idx = level >> 6;
        self.block_counts[block_idx].fetch_add(1, Ordering::Relaxed);
        let _ = old;
        self.bits.set_bucket(level);
    }
    #[inline]
    pub fn pop_batch(&self, cutoff: usize) -> Option<Batch> {
        if cutoff >= self.n_buckets {
            return None;
        }
        let idx = self.bits.first_set_at_most(cutoff)?;
        let q = self.buckets[idx].queue_or_init();
        if let Ok(batch) = q.pop() {
            let prev = self.buckets[idx].count.fetch_sub(1, Ordering::Relaxed);
            debug_assert!(prev > 0);
            let block_idx = idx >> 6;
            self.block_counts[block_idx].fetch_sub(1, Ordering::Relaxed);
            if prev == 1 {
                self.bits.clear_bucket(idx);
            }
            Some(batch)
        } else {
            if self.buckets[idx].count.load(Ordering::Relaxed) == 0 {
                self.bits.clear_bucket(idx);
            }
            None
        }
    }
    pub fn approx_len(&self) -> usize {
        self.block_counts
            .iter()
            .map(|c| c.load(Ordering::Relaxed))
            .sum()
    }

    pub fn estimate_cutoff(&self, target_batches_per_subiter: usize) -> Option<usize> {
        if target_batches_per_subiter == 0 {
            // caso degenere: il primo bucket non vuoto, altrimenti 0
            if let Some(idx) = self
                .bits
                .first_set_at_most(self.n_buckets.saturating_sub(1))
            {
                return Some(idx);
            }
            if self.approx_len() > 0 {
                eprintln!("Incoerenza: bitarray vuota ma contatori non nulli");
            }
            return None;
        }

        let n_blocks = self.block_counts.len();
        let mut total = 0usize;
        let mut block = 0usize;

        // 1) avanza a blocchi finché superi (o raggiungi) il target
        while block < n_blocks {
            let c = self.block_counts[block].load(Ordering::Relaxed);
            if c == 0 {
                block += 1;
                continue;
            }
            if total + c >= target_batches_per_subiter {
                // 2) blocco critico: raffina nei 64 bucket del blocco
                let start_idx = block << 6;
                let end_idx = ((block + 1) << 6).min(self.n_buckets);

                // somma progressiva fino a raggiungere/superare il target
                for idx in start_idx..end_idx {
                    let ci = self.buckets[idx].count.load(Ordering::Relaxed);
                    if ci == 0 {
                        continue;
                    }
                    total += ci;
                    if total >= target_batches_per_subiter {
                        return Some(idx);
                    }
                }

                // Non abbiamo raggiunto il target all'interno del blocco:
                // ritorna l’ultimo bucket non vuoto nel blocco (best-effort coerente).
                for idx in (start_idx..end_idx).rev() {
                    if self.buckets[idx].count.load(Ordering::Relaxed) > 0 {
                        return Some(idx);
                    }
                }
                // Se il blocco risulta vuoto (contatore impreciso), continua coi blocchi successivi
                block += 1;
                continue;
            } else {
                total += c;
                block += 1;
            }
        }

        // 3) Non c’è abbastanza lavoro per il target:
        // ritorna l’ultimo bucket non vuoto globale, o n_buckets-1 se tutto vuoto.
        for idx in (0..self.n_buckets).rev() {
            if self.buckets[idx].count.load(Ordering::Relaxed) > 0 {
                return Some(idx);
            }
        }
        if self.approx_len() > 0 {
            eprintln!("Incoerenza: bitarray vuota ma contatori non nulli");
        }
        None
    }
}
impl Drop for SharedPQ {
    fn drop(&mut self) {
        for b in &self.buckets {
            let p = b.queue.load(Ordering::Relaxed);
            if !p.is_null() {
                unsafe {
                    drop(Box::from_raw(p));
                }
            }
        }
    }
}

pub struct IterStats {
    pub iteration: u16,
    pub total_error: usize,
    pub max_error: usize,
    pub active_nodes: usize,
    pub work_done: usize,
}

pub struct RunResult {
    pub coreness: Vec<usize>,
    pub elapsed: Duration,
    pub iterations: u16,
    pub edges_processed: usize,
    pub iter_stats: Vec<IterStats>,
}

pub struct Graph {
    pub num_nodes: u32,
    pub offsets: Vec<u32>,
    pub neighbors: Vec<u32>,
    pub avg_deg: u32,
    pub max_deg: u32,
    pub name: String,
}

impl Graph {
    pub fn from_binary_csr(path: &Path) -> io::Result<Self> {
        let (offsets, neighbors) = read_binary_csr(path)?;
        let num_nodes = (offsets.len() - 1) as u32;
        let num_edges = neighbors.len() as u32;
        let max_deg = offsets.windows(2).map(|w| w[1] - w[0]).max().unwrap_or(0);
        Ok(Graph {
            num_nodes,
            offsets,
            neighbors,
            name: graph_name(path),
            avg_deg: if num_nodes > 0 {
                num_edges / num_nodes
            } else {
                0
            },
            max_deg: max_deg,
        })
    }

    pub fn run(
        &self,
        num_threads: usize,
        chunk_size: usize,
        vgc_enabled: bool,
        vgc_threshold: usize,
        target_batches_per_subiter: usize,
        pin: PinMode,
        correct_coreness: Option<&Vec<usize>>,
    ) -> RunResult {
        if pin == PinMode::Nopin {
            unpin_current_thread();
        } else {
            pin_current_thread(pin, 0);
        }

        let batch_budget = BatchBudget {
            min_nodes: 1,
            max_nodes: chunk_size, // cardinalità massima per batch
            max_edges: self.avg_deg as usize * chunk_size, // budget in archi per batch
        };

        let mapper = ExpoSubBuckets::new(self.max_deg as usize, 512, 64);

        let shared_pq = Arc::new(SharedPQ::new(mapper.total_buckets()));

        // Barriera condivisa
        let phase_barrier = Arc::new(Barrier::new(num_threads));

        // Controllo coordinatore/worker
        let end_iteration = Arc::new(AtomicBool::new(false));
        let terminate = Arc::new(AtomicBool::new(false));
        let current_priority = Arc::new(AtomicUsize::new(2));

        let nodes: &[u32] = &self.offsets;
        let edges: &[u32] = &self.neighbors;

        let threads_working = Arc::new(AtomicUsize::new(num_threads));

        let edges_processed = Arc::new(AtomicUsize::new(0));
        let total_error = Arc::new(AtomicUsize::new(0));
        let max_error = Arc::new(AtomicUsize::new(0));
        let active_nodes = Arc::new(AtomicUsize::new(0));

        let finish = Mutex::new(None);
        let iter_stats = Mutex::new(Vec::new());

        let info = Arc::new(InfoStore::new(self.num_nodes as usize));

        unpin_current_thread();

        thread::scope(|scope| {
            for tid in 0..num_threads {
                let info = Arc::clone(&info);
                let phase_barrier = Arc::clone(&phase_barrier);
                let offsets = nodes;
                let neighbors = edges;
                let end_iteration = Arc::clone(&end_iteration);
                let terminate = Arc::clone(&terminate);
                let current_priority = Arc::clone(&current_priority);
                let threads_working = Arc::clone(&threads_working);
                let edges_processed = Arc::clone(&edges_processed);
                let shared_pq = Arc::clone(&shared_pq);
                let total_error = Arc::clone(&total_error);
                let max_error = Arc::clone(&max_error);
                let active_nodes = Arc::clone(&active_nodes);
                let finish = &finish;
                let iter_stats = &iter_stats;

                scope.spawn(move || match correct_coreness {
                    None => thread_routine(
                        tid,
                        info,
                        shared_pq,
                        phase_barrier,
                        offsets,
                        neighbors,
                        end_iteration,
                        terminate,
                        current_priority,
                        batch_budget,
                        threads_working,
                        edges_processed,
                        num_threads,
                        mapper,
                        vgc_enabled,
                        vgc_threshold,
                        target_batches_per_subiter,
                        pin,
                        finish,
                    ),
                    Some(correct_coreness) => thread_routine_diagnostics(
                        tid,
                        info,
                        shared_pq,
                        phase_barrier,
                        offsets,
                        neighbors,
                        end_iteration,
                        terminate,
                        current_priority,
                        batch_budget,
                        threads_working,
                        edges_processed,
                        num_threads,
                        mapper,
                        vgc_enabled,
                        vgc_threshold,
                        target_batches_per_subiter,
                        pin,
                        correct_coreness,
                        total_error,
                        max_error,
                        active_nodes,
                        iter_stats,
                    ),
                });
            }
        });

        let (elapsed, iterations) = finish.into_inner().unwrap().unwrap_or((Duration::ZERO, 0));
        RunResult {
            coreness: (0..self.num_nodes as usize)
                .map(|i| estab::estimate(info.load_estab(i, Relaxed)) as usize)
                .collect(),
            elapsed,
            iterations,
            edges_processed: edges_processed.load(Relaxed),
            iter_stats: iter_stats.into_inner().unwrap(),
        }
    }
}

#[inline(always)]
pub fn thread_routine(
    tid: usize,
    info: Arc<InfoStore>,
    shared_pq: Arc<SharedPQ>,
    phase_barrier: Arc<Barrier>,
    offsets: &[u32],
    neighbors: &[u32],
    end_iteration: Arc<AtomicBool>,
    terminate: Arc<AtomicBool>,
    current_priority: Arc<AtomicUsize>,
    batch_budget: BatchBudget,
    threads_working: Arc<AtomicUsize>,
    edges_processed: Arc<AtomicUsize>,
    num_threads: usize,
    mapper: ExpoSubBuckets,
    vgc_enabled: bool,
    vgc_threshold: usize,
    target_batches_per_subiter: usize,
    pin: PinMode,
    finish: &Mutex<Option<(Duration, u16)>>,
) {
    //=================================================================

    // Pinning..
    pin_current_thread(pin, tid);

    let target_batches_per_subiteration = num_threads * target_batches_per_subiter;

    // prefilling disgiunto per owner: nessuna barriera necessaria
    // ogni thread si prende una parte in base al proprio tid

    let mut local_queues: DualLocalPQ = DualLocalPQ::new(
        mapper,
        Arc::clone(&shared_pq),
        batch_budget,
        vgc_enabled,
        vgc_threshold,
    );
    local_queues.current_mut().vgc_current = vgc_threshold;

    let n = info.num_nodes;
    let chunk = (n + num_threads - 1) / num_threads;
    let start = tid * chunk;
    let end = (start + chunk).min(n);
    let start_t = Instant::now();

    for u in start..end {
        let deg = (offsets[u + 1] - offsets[u]) as u32;
        // inizializzo estimate e stability
        info.store_estab(u, (deg, -(2 * deg as i32)));

        info.set_degree(u, deg);
        if deg > 1 {
            info.set_last_update(u, 0);
            local_queues
                .current_mut()
                .push_node(deg as usize, 0, u, info.degree_of(u) as usize);
        }
    }
    local_queues.current_mut().flush(usize::MAX);

    // Fine prefilling
    phase_barrier.wait();
    //================================================
    // Inizio iterazioni
    //================================================

    let mut count = Vec::new();
    let mut temp = Vec::new();

    let mut iter: u16 = 0;
    let mut edges = 0;
    let mut prio = 0;

    loop {
        iter += 1;
        if terminate.load(Ordering::Relaxed) {
            break;
        }

        end_iteration.store(false, Ordering::Relaxed);

        loop {
            //=========================================
            // Sottoiterazione
            //=========================================

            let old_prio = prio;
            prio = current_priority.load(Ordering::Relaxed);
            let max_prio = mapper.bucket_span(prio).1;

            // estraggo batch dalla coda condivisa
            if vgc_threshold == 1 {
                while let Some(u) = local_queues.current_mut().pop_first(prio) {
                    info.set_last_update(u, iter);
                    edges += info.degree_of(u) as usize;
                    compute_index(
                        u,
                        &info,
                        offsets,
                        neighbors,
                        &mut count,
                        &mut temp,
                        max_prio,
                        old_prio,
                        iter,
                        &mut local_queues,
                    );
                }
            } else {
                while let Some(u) = local_queues.current_mut().pop_node(prio) {
                    info.set_last_update(u, iter);
                    edges += info.degree_of(u) as usize;
                    compute_index(
                        u,
                        &info,
                        offsets,
                        neighbors,
                        &mut count,
                        &mut temp,
                        max_prio,
                        old_prio,
                        iter,
                        &mut local_queues,
                    );
                }
            }

            phase_barrier.wait();
            local_queues.current_mut().flush(usize::MAX);

            // l'ultimo thread a finire aggiorna le variabili di controllo
            if threads_working.fetch_sub(1, Ordering::Relaxed) == 1 {
                // ultimo thread a finire
                threads_working.store(num_threads, Ordering::Relaxed);

                let new_prio = shared_pq.estimate_cutoff(target_batches_per_subiteration);

                if let Some(p) = new_prio {
                    current_priority.store(p, Ordering::Relaxed);
                } else {
                    end_iteration.store(true, Ordering::Relaxed);
                }
            }
            phase_barrier.wait();
            if end_iteration.load(Ordering::Relaxed) {
                edges_processed.fetch_add(edges, Ordering::Relaxed);
                edges = 0;
                break;
            }
        }
        local_queues.flip();
        local_queues.current_mut().flush(usize::MAX);

        //l'ultimo thread a finire controlla se terminare
        if threads_working.fetch_sub(1, Ordering::Relaxed) == 1 {
            // ultimo thread a finire
            threads_working.store(num_threads, Ordering::Relaxed);
            let new_prio = shared_pq.estimate_cutoff(target_batches_per_subiteration);
            if let Some(p) = new_prio {
                current_priority.store(p, Ordering::Relaxed);
            } else {
                current_priority.store(0, Ordering::Relaxed);
                terminate.store(true, Ordering::Relaxed);
            }
        }
        phase_barrier.wait();
    }
    edges_processed.fetch_add(edges, Ordering::Relaxed);

    if threads_working.fetch_sub(1, Ordering::Relaxed) == 1 {
        *finish.lock().unwrap() = Some((start_t.elapsed(), iter));
    }
}

#[inline(always)]
pub fn thread_routine_diagnostics(
    tid: usize,
    info: Arc<InfoStore>,
    shared_pq: Arc<SharedPQ>,
    phase_barrier: Arc<Barrier>,
    offsets: &[u32],
    neighbors: &[u32],
    end_iteration: Arc<AtomicBool>,
    terminate: Arc<AtomicBool>,
    current_priority: Arc<AtomicUsize>,
    batch_budget: BatchBudget,
    threads_working: Arc<AtomicUsize>,
    edges_processed: Arc<AtomicUsize>,
    num_threads: usize,
    mapper: ExpoSubBuckets,
    vgc_enabled: bool,
    vgc_threshold: usize,
    target_batches_per_subiter: usize,
    pin: PinMode,
    correct_coreness: &Vec<usize>,
    total_error: Arc<AtomicUsize>,
    max_error: Arc<AtomicUsize>,
    nodes_processed: Arc<AtomicUsize>,
    iter_stats: &Mutex<Vec<IterStats>>,
) {
    //=================================================================

    // Pinning..
    pin_current_thread(pin, tid);

    let target_batches_per_subiteration = num_threads * target_batches_per_subiter;

    // prefilling disgiunto per owner: nessuna barriera necessaria
    // ogni thread si prende una parte in base al proprio tid

    let mut local_queues: DualLocalPQ = DualLocalPQ::new(
        mapper,
        Arc::clone(&shared_pq),
        batch_budget,
        vgc_enabled,
        vgc_threshold,
    );
    local_queues.current_mut().vgc_current = vgc_threshold;

    let n = info.num_nodes;
    let chunk = (n + num_threads - 1) / num_threads;
    let start = tid * chunk;
    let end = (start + chunk).min(n);

    for u in start..end {
        let deg = (offsets[u + 1] - offsets[u]) as u32;
        // inizializzo estimate e stability
        info.store_estab(u, (deg, -(2 * deg as i32)));

        info.set_degree(u, deg);
        if deg > 1 {
            info.set_last_update(u, 0);
            local_queues
                .current_mut()
                .push_node(deg as usize, 0, u, info.degree_of(u) as usize);
        }
    }
    local_queues.current_mut().flush(usize::MAX);

    // Fine prefilling
    phase_barrier.wait();
    //================================================
    // Inizio iterazioni
    //================================================

    let mut count = Vec::new();
    let mut temp = Vec::new();

    let mut iter: u16 = 0;
    let mut edges = 0;
    let mut prio = 0;

    let mut local_nodes_processed = 0usize;
    let node_chunk = (n + num_threads - 1) / num_threads;
    let node_start = tid * node_chunk;
    let node_end = (node_start + node_chunk).min(n);

    loop {
        iter += 1;
        if terminate.load(Ordering::Relaxed) {
            break;
        }

        // Misurazione errore globale su tutti i nodi all'inizio dell'iterazione
        let mut local_total_err = 0usize;
        let mut local_max_err = 0usize;
        for u in node_start..node_end {
            let est = estab::estimate(info.load_estab(u, Ordering::Relaxed)) as usize;
            let err = est.abs_diff(correct_coreness[u]);
            local_total_err += err;
            local_max_err = local_max_err.max(err);
        }
        total_error.fetch_add(local_total_err, Ordering::Relaxed);
        max_error.fetch_max(local_max_err, Ordering::Relaxed);
        phase_barrier.wait();

        end_iteration.store(false, Ordering::Relaxed);

        loop {
            //=========================================
            // Sottoiterazione
            //=========================================

            let old_prio = prio;
            prio = current_priority.load(Ordering::Relaxed);
            let max_prio = mapper.bucket_span(prio).1;

            // estraggo batch dalla coda condivisa
            if vgc_threshold == 1 {
                while let Some(u) = local_queues.current_mut().pop_first(prio) {
                    info.set_last_update(u, iter);
                    edges += info.degree_of(u) as usize;
                    local_nodes_processed += 1;

                    compute_index(
                        u,
                        &info,
                        offsets,
                        neighbors,
                        &mut count,
                        &mut temp,
                        max_prio,
                        old_prio,
                        iter,
                        &mut local_queues,
                    );
                }
            } else {
                while let Some(u) = local_queues.current_mut().pop_node(prio) {
                    info.set_last_update(u, iter);
                    edges += info.degree_of(u) as usize;
                    local_nodes_processed += 1;

                    compute_index(
                        u,
                        &info,
                        offsets,
                        neighbors,
                        &mut count,
                        &mut temp,
                        max_prio,
                        old_prio,
                        iter,
                        &mut local_queues,
                    );
                }
            }

            edges_processed.fetch_add(edges, Ordering::Relaxed);
            nodes_processed.fetch_add(local_nodes_processed, Ordering::Relaxed);
            edges = 0;
            local_nodes_processed = 0;

            phase_barrier.wait();
            local_queues.current_mut().flush(usize::MAX);

            // l'ultimo thread a finire aggiorna le variabili di controllo
            if threads_working.fetch_sub(1, Ordering::Relaxed) == 1 {
                // ultimo thread a finire
                threads_working.store(num_threads, Ordering::Relaxed);

                let new_prio = shared_pq.estimate_cutoff(target_batches_per_subiteration);

                if let Some(p) = new_prio {
                    current_priority.store(p, Ordering::Relaxed);
                } else {
                    end_iteration.store(true, Ordering::Relaxed);

                    // algorithm,graph,num_nodes,num_edges,iteration,total_error,max_error,active_nodes,work_done
                    iter_stats.lock().unwrap().push(IterStats {
                        iteration: iter,
                        total_error: total_error.load(Ordering::Relaxed),
                        max_error: max_error.load(Ordering::Relaxed),
                        active_nodes: nodes_processed.load(Ordering::Relaxed),
                        work_done: edges_processed.load(Ordering::Relaxed),
                    });
                    total_error.store(0, Ordering::Relaxed);
                    max_error.store(0, Ordering::Relaxed);
                    nodes_processed.store(0, Ordering::Relaxed);
                    edges_processed.store(0, Ordering::Relaxed);
                }
            }
            phase_barrier.wait();
            if end_iteration.load(Ordering::Relaxed) {
                break;
            }
        }
        local_queues.flip();
        local_queues.current_mut().flush(usize::MAX);

        //l'ultimo thread a finire controlla se terminare
        if threads_working.fetch_sub(1, Ordering::Relaxed) == 1 {
            // ultimo thread a finire
            threads_working.store(num_threads, Ordering::Relaxed);
            let new_prio = shared_pq.estimate_cutoff(target_batches_per_subiteration);
            if let Some(p) = new_prio {
                current_priority.store(p, Ordering::Relaxed);
            } else {
                current_priority.store(0, Ordering::Relaxed);
                terminate.store(true, Ordering::Relaxed);
            }
        }
        phase_barrier.wait();
    }
    edges_processed.fetch_add(edges, Ordering::Relaxed);
}

#[derive(Parser, Debug)]
#[command(name = "fasterk")]
struct FasterkArgs {
    #[command(flatten)]
    common: Args,

    #[arg(long, default_value_t = 64, help = "Dimensione massima di un batch")]
    batch_size: usize,

    #[arg(
        long,
        default_value_t = 7,
        help = "Numero di batch per sottoiterazione, per thread"
    )]
    target_batches_per_subiteration: usize,

    #[arg(long, default_value_t = 0, help = "Soglia VGC (0 = VGC disattivato)")]
    vgc_threshold: usize,
}

fn main() -> ExitCode {
    let args = FasterkArgs::parse();
    args.common.validate::<FasterkArgs>();
    match run(args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("errore: {}", e);
            ExitCode::FAILURE
        }
    }
}

fn run(args: FasterkArgs) -> io::Result<()> {
    let common = &args.common;
    let vgc_enabled = args.vgc_threshold > 0;

    pin_current_thread(PinMode::Noht, 0);
    let graph = Graph::from_binary_csr(&common.graph)?;
    let num_arcs = graph.offsets[graph.num_nodes as usize];

    let result = graph.run(
        common.threads,
        args.batch_size,
        vgc_enabled,
        args.vgc_threshold,
        args.target_batches_per_subiteration,
        common.pin,
        None,
    );

    // algorithm,graph,num_nodes,num_edges,num_threads,execution_time,iterations,work,vgc_threshold,batch_size,batches_per_subiter
    println!(
        "FASTERK_{},{},{},{},{},{:.6},{},{:.2},{},{},{}",
        common.pin.label(),
        graph.name,
        graph.num_nodes,
        num_arcs,
        common.threads,
        result.elapsed.as_secs_f64(),
        result.iterations,
        result.edges_processed as f64 / num_arcs as f64,
        args.vgc_threshold,
        args.batch_size,
        common.threads * args.target_batches_per_subiteration
    );

    if let Some(path) = &common.measure {
        let measured = graph.run(
            common.threads,
            args.batch_size,
            vgc_enabled,
            args.vgc_threshold,
            args.target_batches_per_subiteration,
            common.pin,
            Some(&result.coreness),
        );
        let mut out = create_measure_file(path)?;
        for stats in &measured.iter_stats {
            writeln!(
                out,
                "fasterk,{},{},{},{},{},{},{},{}",
                graph.name,
                graph.num_nodes,
                num_arcs,
                stats.iteration,
                stats.total_error,
                stats.max_error,
                stats.active_nodes,
                stats.work_done
            )?;
        }
        out.flush()?;
    }

    if let Some(path) = &common.output {
        write_coreness(path, &result.coreness)?;
    }
    Ok(())
}

#[inline(always)]
pub fn compute_index(
    u: usize,
    nodes: &InfoStore,
    offsets: &[u32],
    neighbors: &[u32],
    count: &mut Vec<u32>,
    temp: &mut Vec<(usize, u32)>,
    current_prio: usize,
    old_prio: usize,
    iter: u16,
    dual: &mut DualLocalPQ,
) {
    let estab = nodes.load_estab(u, Ordering::SeqCst);
    let old_stab = estab::stability(estab);
    let k = estab::estimate(estab);
    if k >= count.len() as u32 {
        count.resize(k as usize + 1, 0);
    }

    count[..=k as usize].fill(0);

    let mut index;
    for neighbor in neighbors_slice(offsets, neighbors, u) {
        let neighbor_estab = nodes.load_estab(*neighbor as usize, Ordering::Relaxed);
        let neighbor_est = estab::estimate(neighbor_estab);

        if neighbor_est > k {
            index = k;
            if neighbor_est <= current_prio as u32 {
                temp.push((*neighbor as usize, neighbor_est));
            }
        } else {
            temp.push((*neighbor as usize, neighbor_est));
            index = neighbor_est;
        }
        count[index as usize] += 1;
    }

    let mut i = k as usize;
    let mut stability = 0;

    while i > 1 {
        count[i - 1] += count[i];
        if count[i] as usize >= i {
            stability = (count[i] as i32) - (i as i32);
            break;
        }
        i -= 1;
    }
    if !nodes.publish_estab(u, i as u32, old_stab, stability) {
        // la nuova stima non è più affidabile, va ricalcolata
        // la stima è comunque cambiata, quindi faccio i decrementi di stability sui vicini
        // con estimate compresa tra i e k
        for (v, neighbor_est) in temp.drain(..) {
            if neighbor_est <= i as u32 {
                continue;
            }
            let result = nodes.fetch_update_stability(v, 1, k, i as u32);

            if let Some((estab_v, crossed)) = result {
                if crossed {
                    dual.push_node(
                        estab::estimate(estab_v) as usize,
                        old_prio,
                        v,
                        nodes.degree_of(v) as usize,
                        nodes.get_last_update(v),
                        iter,
                    );
                }
            }
        }
        compute_index(
            u,
            nodes,
            offsets,
            neighbors,
            count,
            temp,
            current_prio,
            old_prio,
            iter,
            dual,
        );
        return;
    }

    for (v, neighbor_est) in temp.drain(..) {
        if neighbor_est <= i as u32 {
            continue;
        }
        let result = nodes.fetch_update_stability(v, 1, k, i as u32);

        if let Some((estab_v, crossed)) = result {
            if crossed {
                dual.push_node(
                    estab::estimate(estab_v) as usize,
                    old_prio,
                    v,
                    nodes.degree_of(v) as usize,
                    nodes.get_last_update(v),
                    iter,
                );
            }
        }
    }
}
