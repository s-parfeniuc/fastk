use fastk::{
    create_measure_file, graph_name, parse_args, pin_current_thread, read_binary_csr,
    write_coreness, Args, PinMode,
};
use parking_lot::Mutex;
use std::cell::UnsafeCell;
use std::collections::VecDeque;
use std::io::{self, Write};
use std::process::ExitCode;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Barrier};
use std::thread;
use std::time::{Duration, Instant};

const BATCH_SIZE: usize = 256;
const TARGET_BATCHES_PER_THREAD: usize = 10;

#[inline(always)]
fn neighbors_slice<'a>(offsets: &'a [usize], neighbors: &'a [usize], v: usize) -> &'a [usize] {
    let start = offsets[v];
    let end = offsets[v + 1];
    &neighbors[start..end]
}

#[cfg(not(target_pointer_width = "64"))]
compile_error!("Questo modulo richiede un usize a 64 bit (target_pointer_width = 64).");

pub mod estab {

    use std::sync::atomic::AtomicUsize;
    use std::sync::atomic::Ordering;

    pub const SHIFT: usize = 32;
    pub const EST_MASK: usize = 0xFFFF_FFFF;
    pub const STAB_MASK: usize = 0xFFFF_FFFF_0000_0000;

    // ---------- pack/unpack con stability firmata (i32) ----------
    #[inline(always)]
    pub const fn pack(stability_i32: i32, estimate: u32) -> usize {
        ((stability_i32 as u32 as usize) << SHIFT) | (estimate as usize)
    }

    #[inline(always)]
    pub const fn estimate(x: usize) -> u32 {
        (x & EST_MASK) as u32
    }

    #[inline(always)]
    pub const fn stability(x: usize) -> i32 {
        // sign-extend dei 32 bit alti
        ((x >> SHIFT) as u32) as i32
    }

    #[inline(always)]
    pub const fn set_estimate(x: usize, est: u32) -> usize {
        (x & STAB_MASK) | (est as usize)
    }

    #[inline(always)]
    pub const fn set_stability(x: usize, stab_i32: i32) -> usize {
        (x & EST_MASK) | (((stab_i32 as u32) as usize) << SHIFT)
    }

    /// Decrementa stability di 'delta' se estimate è compresa tra old_est (escluso) e new_est (incluso).
    /// Restituisce Some((new_stab, crossed)) se l'aggiornamento è avvenuto, None altrimenti. crossed è true se si è passati da stability non negativa a negativa.
    #[inline(always)]
    pub fn fetch_update_stability(
        a: &AtomicUsize,
        delta: i32,
        old_est: u32,
        new_est: u32,
        max: i32,
    ) -> Option<(usize, bool)> {
        if !(new_est < old_est) {
            return None;
        }
        match a.fetch_update(Ordering::SeqCst, Ordering::Relaxed, |cur| {
            let est = self::estimate(cur);

            let s = self::stability(cur);
            if (new_est < est && est <= old_est) || (new_est < est && s <= max) {
                let new_stability = s - delta;
                Some(self::set_stability(cur, new_stability))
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
    /// Restituisce true se la nuova stability è non negativa. Altrimenti restituisce false, che
    /// significa che la stima appena calcolata non è più affidabile e va ricalcolata.
    #[inline(always)]
    pub fn publish_estab(a: &AtomicUsize, new_est: u32, old_stab: i32, new_stab: i32) -> bool {
        let delta = new_stab - old_stab;
        let result = a
            .fetch_update(Ordering::SeqCst, Ordering::Relaxed, |cur| {
                let current_stab = self::stability(cur);
                let next_stab = current_stab + delta;
                let temp = self::set_estimate(cur, new_est);
                Some(self::set_stability(temp, next_stab))
            })
            .expect("error in publish_estab");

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
    max_degree: i32,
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
            max_degree: 0,
        }
    }
    #[inline(always)]
    pub fn load_estab(&self, id: usize, ordering: Ordering) -> usize {
        self.estimate_stability[id].load(ordering)
    }

    #[inline(always)]
    pub fn store_estab(&self, id: usize, (estimate, stability): (u32, i32)) {
        self.estimate_stability[id].store(estab::pack(stability, estimate), Ordering::Relaxed);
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
        estab::fetch_update_stability(
            &self.estimate_stability[id],
            delta,
            old_est,
            new_est,
            self.max_degree as i32,
        )
    }

    #[inline(always)]
    pub unsafe fn info_cell_mut(&self, id: usize) -> *mut (State, u32) {
        // otteniamo &mut Box<[(State,u32)]> da UnsafeCell
        let p_box: *mut Box<[(State, u32)]> = self.info.get();
        // puntatore base all'array
        let base: *mut (State, u32) = (*p_box).as_mut_ptr();
        base.add(id)
    }

    /// restituise l'informazione associata al nodo `id`
    #[inline(always)]
    pub fn get_info(&self, id: usize) -> (State, u32) {
        unsafe { *self.info_cell_mut(id) }
    }

    #[inline(always)]
    pub fn set_degree(&self, id: usize, deg: u32) {
        unsafe {
            (*self.info_cell_mut(id)).1 = deg;
        }
    }

    #[inline(always)]
    pub fn set_last_update(&self, id: usize, iter: usize) {
        unsafe {
            (*self.info_cell_mut(id)).0.last_update = iter as u16;
        }
    }

    /// Restituisce il grado del nodo `id`.
    pub fn degree_of(&self, id: usize) -> u32 {
        unsafe { (*self.info_cell_mut(id)).1 }
    }
}

unsafe impl Send for InfoStore {}
unsafe impl Sync for InfoStore {}

// ==============================================
// Batch, code locali e coda condivisa batchizzata
// ==============================================

#[derive(Debug)]
pub struct Batch {
    pub edges: usize,      // somma dei gradi dei nodi
    pub nodes: Vec<usize>, // nodi (no-copy)
}
impl Batch {
    #[inline]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }
}

#[derive(Copy, Clone, Debug)]
pub struct BatchBudget {
    pub min_nodes: usize, // soglia di chiusura
    pub max_nodes: usize, // limite duro
    pub max_edges: usize, // limite duro (attivo se len >= min_nodes)
}

// Coda locale: per ogni livello l'ultimo elemento è il batch aperto
pub struct BatchPQ {
    buckets: Vec<VecDeque<Batch>>,
    budget: BatchBudget,
    first_non_empty: usize,
}

impl BatchPQ {
    pub fn new(budget: BatchBudget) -> Self {
        Self {
            buckets: Vec::new(),
            budget,
            first_non_empty: 0,
        }
    }

    #[inline]
    pub fn ensure_level(&mut self, k: usize) {
        if k >= self.buckets.len() {
            self.buckets.resize_with(k + 1, VecDeque::new);
        }
    }

    #[inline]
    pub fn push_node(&mut self, prio: usize, node: usize, deg: usize) {
        self.ensure_level(prio);

        if prio < self.first_non_empty {
            self.first_non_empty = prio;
        }

        if self.buckets[prio].is_empty() {
            self.buckets[prio].push_back(Batch {
                edges: deg,
                nodes: vec![node],
            });
            return;
        }
        let batch = self.buckets[prio].back_mut().unwrap();
        batch.edges += deg;
        batch.nodes.push(node);
        if batch.len() >= self.budget.min_nodes {
            if batch.edges > self.budget.max_edges || batch.len() >= self.budget.max_nodes {
                self.buckets[prio].push_back(Batch {
                    edges: 0,
                    nodes: Vec::with_capacity(self.budget.max_nodes),
                })
            }
        }
    }
    pub fn is_empty(&self) -> bool {
        self.buckets.iter().all(|q| q.is_empty())
    }

    pub fn pop_batch(&mut self, cutoff: usize) -> Option<Batch> {
        if self.first_non_empty >= self.buckets.len() {
            return None;
        }
        while self.first_non_empty < self.buckets.len()
            && self.buckets[self.first_non_empty].is_empty()
        {
            self.first_non_empty += 1;
        }
        if self.first_non_empty >= self.buckets.len() || self.first_non_empty > cutoff {
            return None;
        }
        let batch = self.buckets[self.first_non_empty].pop_front();
        batch
    }

    pub fn force_merge_from(&mut self, other: &mut Self) {
        self.ensure_level(other.buckets.len().saturating_sub(1));
        other.ensure_level(self.buckets.len().saturating_sub(1));
        self.first_non_empty = self.first_non_empty.min(other.first_non_empty);
        for i in other.first_non_empty..self.buckets.len().max(other.buckets.len()) {
            while !other.buckets[i].is_empty() {
                self.buckets[i].push_back(other.buckets[i].pop_front().unwrap());
            }
        }
        other.first_non_empty = other.buckets.len();
    }

    pub fn estimate_cutoff(&self, target_batches_per_subiter: usize) -> usize {
        let mut cutoff = self.first_non_empty;
        let mut sum = 0;
        while sum < target_batches_per_subiter && cutoff < self.buckets.len() {
            sum += self.buckets[cutoff].len();
            cutoff += 1;
        }
        cutoff
    }
}

pub struct DualPQLocal {
    queues: [BatchPQ; 2],
    cur: usize, // 0 o 1
}

impl DualPQLocal {
    pub fn new(budget: BatchBudget) -> Self {
        Self {
            queues: [BatchPQ::new(budget), BatchPQ::new(budget)],
            cur: 0,
        }
    }

    #[inline]
    pub fn current_mut(&mut self) -> &mut BatchPQ {
        &mut self.queues[self.cur]
    }

    #[inline]
    pub fn next_mut(&mut self) -> &mut BatchPQ {
        &mut self.queues[self.cur ^ 1]
    }

    /// Scambia current e next (da chiamare a fine **iterazione**, non di sottoiterazione).
    #[inline]
    pub fn flip(&mut self) {
        self.cur ^= 1;
    }
}

pub struct DualPQShared {
    queues: [Arc<Mutex<BatchPQ>>; 2],
    cur: AtomicUsize, // 0 o 1
}
unsafe impl Send for DualPQShared {}
unsafe impl Sync for DualPQShared {}

impl DualPQShared {
    pub fn new(budget: BatchBudget) -> Arc<Self> {
        Arc::new(Self {
            queues: [
                Arc::new(Mutex::new(BatchPQ::new(budget))),
                Arc::new(Mutex::new(BatchPQ::new(budget))),
            ],
            cur: AtomicUsize::new(0),
        })
    }

    #[inline]
    pub fn current(&self) -> Arc<Mutex<BatchPQ>> {
        let i = self.cur.load(Ordering::Relaxed) & 1;
        Arc::clone(&self.queues[i])
    }

    /// Flip di iterazione (il coordinatore lo invoca una sola volta a fine iterazione).
    pub fn flip(&self) {
        let old = self.cur.load(Ordering::Relaxed) & 1;
        let newi = old ^ 1;
        self.cur.store(newi, Ordering::Release);
    }
}

#[derive(Clone, Copy, Default)]
pub struct IterStats {
    pub total_error: usize,
    pub max_error: usize,
    pub active_nodes: usize,
    pub work_done: usize,
}

fn add_iter_stats(
    iter_stats: &Mutex<Vec<IterStats>>,
    iter: usize,
    update: impl FnOnce(&mut IterStats),
) {
    let mut stats = iter_stats.lock();
    if stats.len() < iter {
        stats.resize_with(iter, IterStats::default);
    }
    update(&mut stats[iter - 1]);
}

pub struct RunResult {
    pub coreness: Vec<u32>,
    pub iterations: usize,
    pub edges_processed: usize,
    pub elapsed: Duration,
    pub iter_stats: Vec<IterStats>,
}

pub struct Graph {
    pub num_nodes: usize,
    pub offsets: Vec<usize>,
    pub neighbors: Vec<usize>,
    pub avg_deg: usize,
}
impl Graph {
    pub fn from_csr((offsets, neighbors): (Vec<usize>, Vec<usize>)) -> Self {
        let num_nodes = offsets.len() - 1;

        //calcolo il grado medio
        let avg_deg = if num_nodes > 0 {
            neighbors.len() / num_nodes
        } else {
            0
        };

        Graph {
            num_nodes,
            offsets,
            neighbors,
            avg_deg,
        }
    }

    pub fn run(
        &self,
        num_threads: usize,
        chunk_size: usize,
        pin: PinMode,
        reference: Option<&[u32]>,
    ) -> RunResult {
        // Parametri
        let batch_budget = BatchBudget {
            min_nodes: 1,
            max_nodes: chunk_size, // cardinalità massima per batch
            max_edges: self.avg_deg * chunk_size, // budget in archi per batch
        };

        let info = Arc::new(InfoStore::new(self.num_nodes));

        // DualQueue condivisa
        let dual = DualPQShared::new(batch_budget);

        // Barriera condivisa
        let phase_barrier = Arc::new(Barrier::new(num_threads));

        // Controllo coordinatore/worker
        let end_iteration = Arc::new(AtomicBool::new(false));
        let terminate = Arc::new(AtomicBool::new(false));
        let current_priority = Arc::new(AtomicUsize::new(2));

        let nodes: &[usize] = &self.offsets;
        let edges: &[usize] = &self.neighbors;

        let threads_working = Arc::new(AtomicUsize::new(num_threads));

        let edges_processed = Arc::new(AtomicUsize::new(0));

        let iter_stats = Mutex::new(Vec::new());
        let iter_stats_ref = &iter_stats;

        let start = Instant::now();
        let iterations = thread::scope(|scope| {
            let mut handles = Vec::with_capacity(num_threads);
            for tid in 0..num_threads {
                let info = Arc::clone(&info);
                let dual = Arc::clone(&dual);
                let phase_barrier = Arc::clone(&phase_barrier);
                let offsets = nodes;
                let neighbors = edges;
                let end_iteration = Arc::clone(&end_iteration);
                let terminate = Arc::clone(&terminate);
                let current_priority = Arc::clone(&current_priority);
                let threads_working = Arc::clone(&threads_working);
                let edges_processed = Arc::clone(&edges_processed);
                handles.push(scope.spawn(move || match reference {
                    None => thread_routine(
                        tid,
                        info,
                        dual,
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
                        pin,
                    ),
                    Some(reference) => thread_routine_measure(
                        tid,
                        info,
                        dual,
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
                        pin,
                        reference,
                        iter_stats_ref,
                    ),
                }));
            }
            handles
                .into_iter()
                .map(|handle| handle.join().unwrap())
                .max()
                .unwrap_or(0)
        });
        let elapsed = start.elapsed();

        RunResult {
            coreness: (0..self.num_nodes)
                .map(|u| estab::estimate(info.load_estab(u, Ordering::Relaxed)))
                .collect(),
            iterations,
            edges_processed: edges_processed.load(Ordering::Relaxed),
            elapsed,
            iter_stats: iter_stats.into_inner(),
        }
    }
}

fn main() -> ExitCode {
    match run(parse_args()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("errore: {}", e);
            ExitCode::FAILURE
        }
    }
}

fn run(args: Args) -> io::Result<()> {
    let graph = Graph::from_csr(read_binary_csr(&args.graph)?);
    let name = graph_name(&args.graph);
    let num_arcs = graph.offsets[graph.num_nodes];

    let result = graph.run(args.threads, BATCH_SIZE, args.pin, None);
    println!(
        "FASTERK_{},{},{},{},{},{:.6},{},{:.2},{},{},{}",
        args.pin.label(),
        name,
        graph.num_nodes,
        num_arcs,
        args.threads,
        result.elapsed.as_secs_f64(),
        result.iterations,
        result.edges_processed as f64 / num_arcs as f64,
        0,
        BATCH_SIZE,
        args.threads * TARGET_BATCHES_PER_THREAD
    );

    if let Some(path) = &args.measure {
        let measured = graph.run(args.threads, BATCH_SIZE, args.pin, Some(&result.coreness));
        let mut out = create_measure_file(path)?;
        for (i, stats) in measured.iter_stats.iter().enumerate() {
            writeln!(
                out,
                "fasterk,{},{},{},{},{},{},{},{}",
                name,
                graph.num_nodes,
                num_arcs,
                i + 1,
                stats.total_error,
                stats.max_error,
                stats.active_nodes,
                stats.work_done
            )?;
        }
        out.flush()?;
    }

    if let Some(path) = &args.output {
        write_coreness(path, &result.coreness)?;
    }
    Ok(())
}

#[inline(always)]
pub fn thread_routine(
    tid: usize,
    info: Arc<InfoStore>,
    dual: Arc<DualPQShared>,
    phase_barrier: Arc<Barrier>,
    offsets: &[usize],
    neighbors: &[usize],
    end_iteration: Arc<AtomicBool>,
    terminate: Arc<AtomicBool>,
    current_priority: Arc<AtomicUsize>,
    batch_budget: BatchBudget,
    threads_working: Arc<AtomicUsize>,
    edges_processed: Arc<AtomicUsize>,
    num_threads: usize,
    pin: PinMode,
) -> usize {
    pin_current_thread(pin, tid);

    //=================================================================
    // inizializzo coda dual locale
    let mut local_queue = DualPQLocal::new(batch_budget);
    let mut count: Vec<u32> = vec![0; 1024];

    let target_batches_per_subiteration = num_threads * TARGET_BATCHES_PER_THREAD;

    // prefilling disgiunto per owner: nessuna barriera necessaria
    // ogni thread si prende una parte in base al proprio tid

    let n = info.num_nodes;
    let chunk = (n + num_threads - 1) / num_threads;
    let start = tid * chunk;
    let end = (start + chunk).min(n);

    for u in start..end {
        let deg = (offsets[u + 1] - offsets[u]) as u32;
        // inizializzo estimate e stability
        info.store_estab(u, (deg, -1 as i32));

        if deg > 1 {
            info.set_degree(u, deg);
            info.set_last_update(u, 1);
            local_queue
                .current_mut()
                .push_node(deg as usize, u, info.degree_of(u) as usize);
        } else {
            info.set_degree(u, deg);
        }
    }

    {
        let cur = dual.current();
        let mut q = cur.lock();
        q.force_merge_from(local_queue.current_mut());
        let last_worker = threads_working.fetch_sub(1, Ordering::Relaxed) == 1;
        if last_worker {
            threads_working.store(num_threads, Ordering::Relaxed);
            current_priority.store(
                q.estimate_cutoff(target_batches_per_subiteration),
                Ordering::Relaxed,
            );
        }
    }

    phase_barrier.wait(); // barrier inizio iterazioni

    //===============================================================
    //==================INIZIO PROTOCOLLO==================
    //===============================================================

    let mut activated: Vec<(usize, u32)> = Vec::with_capacity(1024);
    let mut temp: Vec<(usize, u32)> = Vec::with_capacity(1024);

    let mut iter = 0;

    let mut prio_range: (usize, usize) = (0, 0);
    // (old_prio, current_prio)
    // se un nodo deve essere reinserito in coda, lo inserisco in next se è già stato processato in questa iterazione
    // oppure se la sua stima è minore di current_prio (quindi non verrà processato in questa sottoiterazione)

    let mut edges = 0;

    // pop da coda locale e condivisa
    // elaborazione nodi
    // reinserimento nodi attivati in coda locale next
    // merge in coda condivisa di next se necessario
    // ultimo thread setta current_priority e end_iteration

    // se end_iteration tutti fanno merge_to_next, flip locale e merge in coda condivisa
    // l'ultimo thread fa flip condiviso e setta terminate se next è vuota

    let mut last_subiter;
    loop {
        iter += 1;
        loop {
            prio_range.0 = prio_range.1;
            prio_range.1 = current_priority.load(Ordering::Relaxed);
            last_subiter = end_iteration.load(Ordering::Relaxed);

            let prio = prio_range.1;
            while let Some(batch) = local_queue.current_mut().pop_batch(prio) {
                edges += batch.edges;
                for &u in batch.nodes.iter() {
                    info.set_last_update(u, iter);
                    compute_index(
                        u,
                        &info,
                        offsets,
                        neighbors,
                        &mut count,
                        &mut activated,
                        &mut temp,
                        prio,
                    );
                    for (u, est) in activated.drain(..) {
                        let deg = info.degree_of(u) as usize;
                        if iter == info.get_info(u).0.last_update as usize {
                            // è già stato processato in questa iterazione
                            local_queue.next_mut().push_node(est as usize, u, deg);
                        } else {
                            local_queue.current_mut().push_node(est as usize, u, deg);
                        }
                    }
                }
            }

            loop {
                if let Some(batch) = {
                    let cur = dual.current();
                    let mut q = cur.lock();
                    q.pop_batch(prio)
                } {
                    edges += batch.edges;
                    for &u in batch.nodes.iter() {
                        compute_index(
                            u,
                            &info,
                            offsets,
                            neighbors,
                            &mut count,
                            &mut activated,
                            &mut temp,
                            prio,
                        );
                    }
                } else {
                    break;
                }
            }

            for (u, est) in activated.drain(..) {
                let deg = info.degree_of(u) as usize;
                info.set_last_update(u, iter);

                local_queue.next_mut().push_node(est as usize, u, deg);
            }

            let last_worker = threads_working.fetch_sub(1, Ordering::Relaxed) == 1;
            if last_worker {
                let cur = dual.current();
                let cur_q = cur.lock();
                if cur_q.is_empty() {
                    dual.flip();
                    end_iteration.store(true, Ordering::Relaxed);
                }
                let p = cur_q.estimate_cutoff(target_batches_per_subiteration);
                current_priority.store(p, Ordering::Relaxed);

                threads_working.store(num_threads, Ordering::Relaxed);
            }

            phase_barrier.wait(); // barrier fine sottoiterazione

            if last_subiter {
                break;
            }
        }
        local_queue.flip();
        {
            let q = dual.current();
            let mut q_lock = q.lock();
            q_lock.force_merge_from(local_queue.current_mut());
        }

        let last_worker = threads_working.fetch_sub(1, Ordering::Relaxed) == 1;
        if last_worker {
            let q = dual.current();
            let q_lock = q.lock();
            end_iteration.store(false, Ordering::Relaxed);
            if q_lock.is_empty() {
                terminate.store(true, Ordering::Relaxed);
            }
            let p = q_lock.estimate_cutoff(target_batches_per_subiteration);
            current_priority.store(p, Ordering::Relaxed);
            threads_working.store(num_threads, Ordering::Relaxed);
        }
        phase_barrier.wait(); // barrier fine iterazione
        if terminate.load(Ordering::Relaxed) {
            break;
        }
    }

    edges_processed.fetch_add(edges, Ordering::Relaxed);

    iter
}

#[inline(always)]
pub fn thread_routine_measure(
    tid: usize,
    info: Arc<InfoStore>,
    dual: Arc<DualPQShared>,
    phase_barrier: Arc<Barrier>,
    offsets: &[usize],
    neighbors: &[usize],
    end_iteration: Arc<AtomicBool>,
    terminate: Arc<AtomicBool>,
    current_priority: Arc<AtomicUsize>,
    batch_budget: BatchBudget,
    threads_working: Arc<AtomicUsize>,
    edges_processed: Arc<AtomicUsize>,
    num_threads: usize,
    pin: PinMode,
    reference: &[u32],
    iter_stats: &Mutex<Vec<IterStats>>,
) -> usize {
    pin_current_thread(pin, tid);

    //=================================================================
    // inizializzo coda dual locale
    let mut local_queue = DualPQLocal::new(batch_budget);
    let mut count: Vec<u32> = vec![0; 1024];

    let target_batches_per_subiteration = num_threads * TARGET_BATCHES_PER_THREAD;

    // prefilling disgiunto per owner: nessuna barriera necessaria
    // ogni thread si prende una parte in base al proprio tid

    let n = info.num_nodes;
    let chunk = (n + num_threads - 1) / num_threads;
    let start = tid * chunk;
    let end = (start + chunk).min(n);

    for u in start..end {
        let deg = (offsets[u + 1] - offsets[u]) as u32;
        // inizializzo estimate e stability
        info.store_estab(u, (deg, -1 as i32));

        if deg > 1 {
            info.set_degree(u, deg);
            info.set_last_update(u, 1);
            local_queue
                .current_mut()
                .push_node(deg as usize, u, info.degree_of(u) as usize);
        } else {
            info.set_degree(u, deg);
        }
    }

    {
        let cur = dual.current();
        let mut q = cur.lock();
        q.force_merge_from(local_queue.current_mut());
        let last_worker = threads_working.fetch_sub(1, Ordering::Relaxed) == 1;
        if last_worker {
            threads_working.store(num_threads, Ordering::Relaxed);
            current_priority.store(
                q.estimate_cutoff(target_batches_per_subiteration),
                Ordering::Relaxed,
            );
        }
    }

    phase_barrier.wait(); // barrier inizio iterazioni

    //===============================================================
    //==================INIZIO PROTOCOLLO==================
    //===============================================================

    let mut activated: Vec<(usize, u32)> = Vec::with_capacity(1024);
    let mut temp: Vec<(usize, u32)> = Vec::with_capacity(1024);

    let mut iter = 0;

    let mut prio_range: (usize, usize) = (0, 0);
    // (old_prio, current_prio)
    // se un nodo deve essere reinserito in coda, lo inserisco in next se è già stato processato in questa iterazione
    // oppure se la sua stima è minore di current_prio (quindi non verrà processato in questa sottoiterazione)

    let mut edges = 0;

    // pop da coda locale e condivisa
    // elaborazione nodi
    // reinserimento nodi attivati in coda locale next
    // merge in coda condivisa di next se necessario
    // ultimo thread setta current_priority e end_iteration

    // se end_iteration tutti fanno merge_to_next, flip locale e merge in coda condivisa
    // l'ultimo thread fa flip condiviso e setta terminate se next è vuota

    let mut last_subiter;
    loop {
        iter += 1;

        let mut total_error = 0;
        let mut max_error = 0;
        for u in start..end {
            let error = estab::estimate(info.load_estab(u, Ordering::Relaxed))
                .abs_diff(reference[u]) as usize;
            total_error += error;
            max_error = max_error.max(error);
        }
        add_iter_stats(iter_stats, iter, |stats| {
            stats.total_error += total_error;
            stats.max_error = stats.max_error.max(max_error);
        });
        phase_barrier.wait();

        let mut active_nodes = 0;
        let mut work_done = 0;

        loop {
            prio_range.0 = prio_range.1;
            prio_range.1 = current_priority.load(Ordering::Relaxed);
            last_subiter = end_iteration.load(Ordering::Relaxed);

            let prio = prio_range.1;
            while let Some(batch) = local_queue.current_mut().pop_batch(prio) {
                edges += batch.edges;
                active_nodes += batch.len();
                work_done += batch.edges;
                for &u in batch.nodes.iter() {
                    info.set_last_update(u, iter);
                    compute_index(
                        u,
                        &info,
                        offsets,
                        neighbors,
                        &mut count,
                        &mut activated,
                        &mut temp,
                        prio,
                    );
                    for (u, est) in activated.drain(..) {
                        let deg = info.degree_of(u) as usize;
                        if iter == info.get_info(u).0.last_update as usize {
                            // è già stato processato in questa iterazione
                            local_queue.next_mut().push_node(est as usize, u, deg);
                        } else {
                            local_queue.current_mut().push_node(est as usize, u, deg);
                        }
                    }
                }
            }

            loop {
                if let Some(batch) = {
                    let cur = dual.current();
                    let mut q = cur.lock();
                    q.pop_batch(prio)
                } {
                    edges += batch.edges;
                    active_nodes += batch.len();
                    work_done += batch.edges;
                    for &u in batch.nodes.iter() {
                        compute_index(
                            u,
                            &info,
                            offsets,
                            neighbors,
                            &mut count,
                            &mut activated,
                            &mut temp,
                            prio,
                        );
                    }
                } else {
                    break;
                }
            }

            for (u, est) in activated.drain(..) {
                let deg = info.degree_of(u) as usize;
                info.set_last_update(u, iter);

                local_queue.next_mut().push_node(est as usize, u, deg);
            }

            let last_worker = threads_working.fetch_sub(1, Ordering::Relaxed) == 1;
            if last_worker {
                let cur = dual.current();
                let cur_q = cur.lock();
                if cur_q.is_empty() {
                    dual.flip();
                    end_iteration.store(true, Ordering::Relaxed);
                }
                let p = cur_q.estimate_cutoff(target_batches_per_subiteration);
                current_priority.store(p, Ordering::Relaxed);

                threads_working.store(num_threads, Ordering::Relaxed);
            }

            phase_barrier.wait(); // barrier fine sottoiterazione

            if last_subiter {
                break;
            }
        }
        add_iter_stats(iter_stats, iter, |stats| {
            stats.active_nodes += active_nodes;
            stats.work_done += work_done;
        });

        local_queue.flip();
        {
            let q = dual.current();
            let mut q_lock = q.lock();
            q_lock.force_merge_from(local_queue.current_mut());
        }

        let last_worker = threads_working.fetch_sub(1, Ordering::Relaxed) == 1;
        if last_worker {
            let q = dual.current();
            let q_lock = q.lock();
            end_iteration.store(false, Ordering::Relaxed);
            if q_lock.is_empty() {
                terminate.store(true, Ordering::Relaxed);
            }
            let p = q_lock.estimate_cutoff(target_batches_per_subiteration);
            current_priority.store(p, Ordering::Relaxed);
            threads_working.store(num_threads, Ordering::Relaxed);
        }
        phase_barrier.wait(); // barrier fine iterazione
        if terminate.load(Ordering::Relaxed) {
            break;
        }
    }

    edges_processed.fetch_add(edges, Ordering::Relaxed);

    iter
}

#[inline(always)]
pub fn compute_index(
    u: usize,
    nodes: &InfoStore,
    offsets: &[usize],
    neighbors: &[usize],
    count: &mut Vec<u32>,
    activated: &mut Vec<(usize, u32)>,
    temp: &mut Vec<(usize, u32)>,
    current_prio: usize,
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
        let neighbor_estab = nodes.load_estab(*neighbor, Ordering::Relaxed);
        let neighbor_est = estab::estimate(neighbor_estab);

        if neighbor_est > k {
            index = k;
            if neighbor_est <= current_prio as u32 {
                temp.push((*neighbor, neighbor_est));
            }
        } else {
            temp.push((*neighbor, neighbor_est));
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
                    activated.push((v, estab::estimate(estab_v)));
                }
            }
        }
        compute_index(
            u,
            nodes,
            offsets,
            neighbors,
            count,
            activated,
            temp,
            current_prio,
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
                activated.push((v, estab::estimate(estab_v)));
            }
        }
    }
}
