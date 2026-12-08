use fastk::{
    create_measure_file, graph_name, parse_args, pin_current_thread, read_binary_csr,
    write_coreness, Args, PinMode,
};
use rayon::iter::IntoParallelRefMutIterator;
use rayon::iter::ParallelIterator;
use std::cmp;
use std::io::{self, Write};
use std::path::Path;
use std::process::ExitCode;
use std::slice;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering;
use std::sync::atomic::Ordering::SeqCst;
use std::sync::Arc;
use std::sync::Barrier;
use std::thread;
use std::time::Instant;

const CHUNK_SIZE: usize = 256;

struct Node {
    id: usize,
    neighbors: Vec<usize>, // lista di indici dei vicini,
    coreness: usize,
}

impl Node {
    pub fn new(n: usize) -> Self {
        Node {
            id: n,
            neighbors: Vec::new(),
            coreness: 0,
        }
    }

    pub fn init(&mut self) {
        // elimina duplicati, se presenti, dalla lista di vicini
        self.neighbors.sort();
        let mut j = 0;
        for i in 1..self.neighbors.len() {
            if self.neighbors[i] != self.neighbors[j] {
                j += 1;
                self.neighbors[j] = self.neighbors[i];
            }
        }
        self.neighbors.truncate(j + 1);
        self.coreness = self.neighbors.len();
    }

    pub fn compute_index(&mut self, est: *const usize) -> bool {
        let core = self.coreness;
        if core == 0 {
            return false;
        }

        let mut count: Vec<usize> = Vec::with_capacity(core + 1);
        count.resize(core + 1, 0);
        unsafe {
            for neighbor in &self.neighbors {
                let k = cmp::min(core, *est.add(*neighbor));
                count[k] += 1;
            }
        }

        for i in (1..core + 1).rev() {
            count[i - 1] += count[i];
        }

        let mut i = core;
        while i > 1 && count[i] < i {
            i -= 1;
        }
        if self.coreness > i {
            self.coreness = i;
            return true;
        }
        return false;
    }
}

struct Graph {
    inmap: Vec<Node>,
    num_nodes: usize,
    num_edges: usize,
    graph_name: String,
}

impl Graph {
    // inizializza tutti i nodi con i valori opportuni, chiamata dopo aver aggiunto tutti i nodi
    pub fn init_graph(&mut self) {
        self.inmap.par_iter_mut().for_each(|x| {
            x.init();
        });
        self.num_edges = self.inmap.iter().map(|x| x.neighbors.len()).sum::<usize>();
        self.num_nodes = self.inmap.len();
    }

    pub fn from_binary_csr(path: &Path) -> io::Result<Self> {
        let (offsets, all_neighbors) = read_binary_csr(path)?;
        let num_nodes = offsets.len() - 1;
        let num_edges = all_neighbors.len();

        let mut inmap: Vec<Node> = (0..num_nodes).map(|id| Node::new(id)).collect();
        for id in 0..num_nodes {
            let start = offsets[id] as usize;
            let end = offsets[id + 1] as usize;
            inmap[id].neighbors = all_neighbors[start..end]
                .iter()
                .map(|&v| v as usize)
                .collect();
            inmap[id].coreness = inmap[id].neighbors.len();
        }

        Ok(Graph {
            inmap,
            num_nodes,
            num_edges,
            graph_name: graph_name(path),
        })
    }

    pub fn coreness_diagnostics(
        &mut self,
        num_threads: usize,
        chunk_size: usize,
        correct_coreness: &Vec<usize>,
        pin: PinMode,
        out: &mut impl Write,
    ) -> io::Result<usize> {
        let n = self.inmap.len();

        // est e active persistenti
        let mut est = vec![0; n];
        for node in &self.inmap {
            est[node.id] = node.coreness;
        }
        let mut active = vec![true; n];

        let est_addr = Arc::new(est.as_mut_ptr() as usize);
        let active_addr = Arc::new(active.as_mut_ptr() as usize);

        // Chunk come (ptr_addr, len)
        let chunks: Vec<(usize, usize)> = self
            .inmap
            .chunks_mut(chunk_size)
            .map(|chunk| (chunk.as_mut_ptr() as usize, chunk.len()))
            .collect();
        let chunk_count = chunks.len();
        let chunks = Arc::new(chunks);

        let index = Arc::new(AtomicUsize::new(0));
        let changed = Arc::new(AtomicBool::new(false));
        let barrier = Arc::new(Barrier::new(num_threads + 1));

        let current_error = Arc::new(AtomicUsize::new(0));
        let current_max_error = Arc::new(AtomicUsize::new(0));
        let current_total_processed_nodes = Arc::new(AtomicUsize::new(0));
        let current_total_processed_edges = Arc::new(AtomicUsize::new(0));

        let mut iterations = 0;
        let mut rows = Vec::new();

        thread::scope(|s| {
            for tid in 0..num_threads {
                let index = Arc::clone(&index);
                let changed = Arc::clone(&changed);
                let chunks = Arc::clone(&chunks);
                let est_addr = Arc::clone(&est_addr);
                let active_addr = Arc::clone(&active_addr);
                let barrier = Arc::clone(&barrier);
                let current_error = Arc::clone(&current_error);
                let current_max_error = Arc::clone(&current_max_error);
                let current_total_processed_nodes = Arc::clone(&current_total_processed_nodes);
                let current_total_processed_edges = Arc::clone(&current_total_processed_edges);

                s.spawn(move || {
                    pin_current_thread(pin, tid);
                    let mut local_updates = Vec::new();
                    let mut local_activated = Vec::new();

                    loop {
                        let mut local_changed = false;
                        barrier.wait(); // inizio iterazione

                        local_updates.clear();
                        local_activated.clear();

                        let est_ptr = *est_addr as *const usize;
                        let active_ptr = *active_addr as *mut bool;

                        let mut local_error = 0;
                        let mut local_max_error = 0;
                        let mut local_processed_nodes = 0;
                        let mut local_processed_edges = 0;

                        // Fase 1: lettura e calcolo
                        loop {
                            let i = index.fetch_add(1, Ordering::Relaxed);
                            if i >= chunk_count {
                                break;
                            }

                            let (addr, len) = chunks[i];
                            let ptr = addr as *mut Node;
                            unsafe {
                                let chunk = slice::from_raw_parts_mut(ptr, len);
                                for node in chunk.iter_mut() {
                                    // accesso diretto a active[node.id]
                                    local_error += (node.coreness as isize
                                        - correct_coreness[node.id] as isize)
                                        .abs()
                                        as usize;
                                    let active_flag = active_ptr.add(node.id);
                                    if !*active_flag {
                                        continue;
                                    }
                                    *active_flag = false;

                                    local_max_error = cmp::max(
                                        local_max_error,
                                        (node.coreness as isize
                                            - correct_coreness[node.id] as isize)
                                            .abs() as usize,
                                    );
                                    local_processed_nodes += 1;
                                    local_processed_edges += node.neighbors.len();
                                    let old_coreness = node.coreness;
                                    if node.compute_index(est_ptr) {
                                        local_updates.push((node.id, node.coreness));
                                        local_changed = true;

                                        // Attiva i vicini con coreness maggiore
                                        for &neighbor_id in &node.neighbors {
                                            if *est_ptr.add(neighbor_id) > node.coreness {
                                                local_activated.push((neighbor_id, old_coreness));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        current_error.fetch_add(local_error, Ordering::Relaxed);
                        current_max_error.fetch_max(local_max_error, Ordering::Relaxed);
                        current_total_processed_nodes
                            .fetch_add(local_processed_nodes, Ordering::Relaxed);
                        current_total_processed_edges
                            .fetch_add(local_processed_edges, Ordering::Relaxed);

                        changed.fetch_or(local_changed, Ordering::Relaxed);
                        barrier.wait(); // fine compute

                        // Fase 2: scrittura
                        unsafe {
                            let est_ptr = *est_addr as *mut usize;
                            let active_ptr = *active_addr as *mut bool;

                            for (id, new_core) in &local_updates {
                                *est_ptr.add(*id) = *new_core;
                            }
                            for &id in &local_activated {
                                *active_ptr.add(id.0) = true;
                            }
                        }

                        let finish = !changed.load(Ordering::Relaxed);
                        barrier.wait(); // fine iterazione
                        if finish {
                            break;
                        }
                    }
                });
            }

            // Coordinatore principale
            loop {
                iterations += 1;
                changed.store(false, Ordering::Relaxed);
                index.store(0, Ordering::Relaxed);

                current_error.store(0, SeqCst);
                current_max_error.store(0, SeqCst);
                current_total_processed_edges.store(0, SeqCst);
                current_total_processed_nodes.store(0, SeqCst);

                barrier.wait(); // inizio iterazione
                barrier.wait(); // dopo compute
                barrier.wait(); // dopo scrittura
                rows.push((
                    iterations,
                    current_error.load(SeqCst),
                    current_max_error.load(SeqCst),
                    current_total_processed_nodes.load(SeqCst),
                    current_total_processed_edges.load(SeqCst),
                ));

                if !changed.load(Ordering::Relaxed) {
                    break;
                }
            }
        });

        //algorithm,graph,num_nodes,num_edges,iteration,mean_error,max_error,active_nodes,work_done
        for (iteration, error, max_error, processed_nodes, processed_edges) in rows {
            writeln!(
                out,
                "fastk,{},{},{},{},{},{},{},{}",
                self.graph_name,
                self.num_nodes,
                self.num_edges,
                iteration,
                error,
                max_error,
                processed_nodes,
                processed_edges
            )?;
        }

        Ok(iterations)
    }

    pub fn coreness_runtime(
        &mut self,
        num_threads: usize,
        chunk_size: usize,
        pin: PinMode,
    ) -> usize {
        let n = self.inmap.len();

        let start = Instant::now();
        // est e active persistenti
        let mut est = vec![0; n];
        for node in &self.inmap {
            est[node.id] = node.coreness;
        }
        let mut active = vec![true; n];

        let est_addr = Arc::new(est.as_mut_ptr() as usize);
        let active_addr = Arc::new(active.as_mut_ptr() as usize);

        // Chunk come (ptr_addr, len)
        let chunks: Vec<(usize, usize)> = self
            .inmap
            .chunks_mut(chunk_size)
            .map(|chunk| (chunk.as_mut_ptr() as usize, chunk.len()))
            .collect();
        let chunk_count = chunks.len();
        let chunks = Arc::new(chunks);

        let index = Arc::new(AtomicUsize::new(0));
        let changed = Arc::new(AtomicBool::new(false));
        let barrier = Arc::new(Barrier::new(num_threads + 1));

        let current_total_processed_edges = Arc::new(AtomicUsize::new(0));

        let mut iterations = 0;

        thread::scope(|s| {
            for tid in 0..num_threads {
                let index = Arc::clone(&index);
                let changed = Arc::clone(&changed);
                let chunks = Arc::clone(&chunks);
                let est_addr = Arc::clone(&est_addr);
                let active_addr = Arc::clone(&active_addr);
                let barrier = Arc::clone(&barrier);
                let current_total_processed_edges = Arc::clone(&current_total_processed_edges);

                s.spawn(move || {
                    pin_current_thread(pin, tid);
                    let mut local_updates = Vec::new();
                    let mut local_activated = Vec::new();

                    loop {
                        let mut local_changed = false;
                        barrier.wait(); // inizio iterazione

                        local_updates.clear();
                        local_activated.clear();

                        let est_ptr = *est_addr as *const usize;
                        let active_ptr = *active_addr as *mut bool;

                        let mut local_processed_edges = 0;

                        // Fase 1: lettura e calcolo
                        loop {
                            let i = index.fetch_add(1, Ordering::Relaxed);
                            if i >= chunk_count {
                                break;
                            }

                            let (addr, len) = chunks[i];
                            let ptr = addr as *mut Node;
                            unsafe {
                                let chunk = slice::from_raw_parts_mut(ptr, len);
                                for node in chunk.iter_mut() {
                                    // accesso diretto a active[node.id]

                                    let active_flag = active_ptr.add(node.id);
                                    if !*active_flag {
                                        continue;
                                    }
                                    *active_flag = false;

                                    local_processed_edges += node.neighbors.len();
                                    let old_coreness = node.coreness;
                                    if node.compute_index(est_ptr) {
                                        local_updates.push((node.id, node.coreness));
                                        local_changed = true;

                                        // Attiva i vicini con coreness maggiore
                                        for &neighbor_id in &node.neighbors {
                                            if *est_ptr.add(neighbor_id) > node.coreness {
                                                local_activated.push((neighbor_id, old_coreness));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        current_total_processed_edges
                            .fetch_add(local_processed_edges, Ordering::Relaxed);

                        changed.fetch_or(local_changed, Ordering::Relaxed);
                        barrier.wait(); // fine compute

                        // Fase 2: scrittura
                        unsafe {
                            let est_ptr = *est_addr as *mut usize;
                            let active_ptr = *active_addr as *mut bool;

                            for (id, new_core) in &local_updates {
                                *est_ptr.add(*id) = *new_core;
                            }
                            for &id in &local_activated {
                                *active_ptr.add(id.0) = true;
                            }
                        }

                        let finish = !changed.load(Ordering::Relaxed);
                        barrier.wait(); // fine iterazione
                        if finish {
                            break;
                        }
                    }
                });
            }

            let mut total_work = 0;
            // Coordinatore principale
            loop {
                iterations += 1;
                changed.store(false, Ordering::Relaxed);
                index.store(0, Ordering::Relaxed);
                current_total_processed_edges.store(0, SeqCst);

                barrier.wait(); // inizio iterazione
                barrier.wait(); // dopo compute
                barrier.wait(); // dopo scrittura

                total_work += current_total_processed_edges.load(SeqCst);

                if !changed.load(Ordering::Relaxed) {
                    //print algorithm,graph,num_nodes,num_edges,num_threads,execution_time,iterations,work,vgc_threshold,batch_size,batches_per_subiter
                    println!(
                        "fastk,{},{},{},{},{},{},{},{},{},{}",
                        self.graph_name,
                        self.num_nodes,
                        self.num_edges,
                        num_threads,
                        start.elapsed().as_secs_f64(),
                        iterations,
                        total_work as f64 / self.num_edges as f64,
                        0,
                        chunk_size,
                        0
                    );
                    break;
                }
            }
        });

        iterations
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
    let mut graph = Graph::from_binary_csr(&args.graph)?;

    graph.init_graph();
    graph.coreness_runtime(args.threads, CHUNK_SIZE, args.pin);
    let coreness: Vec<usize> = graph.inmap.iter().map(|x| x.coreness).collect();

    if let Some(path) = &args.measure {
        let mut out = create_measure_file(path)?;
        graph.init_graph();
        graph.coreness_diagnostics(args.threads, CHUNK_SIZE, &coreness, args.pin, &mut out)?;
        out.flush()?;
    }

    if let Some(path) = &args.output {
        write_coreness(path, &coreness)?;
    }
    Ok(())
}
