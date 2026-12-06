// prepare_graphs: directed text edge list -> normalised undirected binary CSR graph

use fastk::write_binary_csr;
use rayon::iter::IntoParallelRefMutIterator;
use rayon::iter::ParallelIterator;
use std::cmp;
use std::fs::File;
use std::io::{self, BufRead};
use std::path::Path;
use std::process::ExitCode;

struct Node {
    neighbors: Vec<usize>, // lista di indici dei vicini,
}

impl Node {
    pub fn new() -> Self {
        Node {
            neighbors: Vec::new(),
        }
    }

    pub fn add_neighbor(&mut self, id: usize) {
        // aggiunge un nuovo vicino
        self.neighbors.push(id);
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
    }
}

struct Graph {
    inmap: Vec<Node>,
    num_nodes: usize,
    num_edges: usize,
}

impl Graph {
    pub fn new() -> Self {
        Graph {
            inmap: Vec::new(),
            num_edges: 0,
            num_nodes: 0,
        }
    }

    pub fn add_edge(&mut self, i: usize, j: usize) {
        if i >= self.inmap.len() || j >= self.inmap.len() {
            let old_len = self.inmap.len();
            let new_len = cmp::max(i, j) + 1;
            for _ in old_len..new_len {
                self.inmap.push(Node::new());
            }
        }
        if i == j {
            return;
        }

        self.inmap[i].add_neighbor(j);
        self.inmap[j].add_neighbor(i);
    }

    // inizializza tutti i nodi con i valori opportuni, chiamata dopo aver aggiunto tutti i nodi
    pub fn init_graph(&mut self) {
        self.inmap.par_iter_mut().for_each(|x| {
            x.init();
        });
        self.num_edges = self.inmap.iter().map(|x| x.neighbors.len()).sum::<usize>();
        self.num_nodes = self.inmap.len();
    }

    // crea un grafo a partire da un file ignorando righe che iniziano con #
    pub fn parse_file(&mut self, filename: &str) -> std::io::Result<()> {
        let file = File::open(filename)?;

        let reader = io::BufReader::new(file);
        for line in reader.lines().into_iter().skip(1) {
            let line = line?;
            if line.starts_with('#') {
                continue;
            }
            let numbers: Vec<usize> = line
                .split_whitespace()
                .filter_map(|s| s.parse().ok())
                .collect();

            if numbers.len() == 2 {
                let _ = self.add_edge(numbers[0], numbers[1]);
            }
        }
        Ok(())
    }
}

// main function: reads a text graph with header "n m" and directed edges "u v",
// normalises it (undirected, no self-loops, no duplicate edges) and writes it as a binary CSR graph
// first argument: input text graph file, second argument: output file for the binary CSR graph
fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: prepare_graphs <input_directed_graph.txt> <output_csr_graph.bin>");
        return ExitCode::FAILURE;
    }
    match run(&args[1], &args[2]) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {}", e);
            ExitCode::FAILURE
        }
    }
}

fn run(input: &str, output: &str) -> io::Result<()> {
    let mut graph = Graph::new();
    graph.parse_file(input)?;
    graph.init_graph();

    // 2. normalised adjacency lists -> CSR (each list is freed as soon as it is copied)
    let num_nodes = graph.num_nodes;
    let mut offsets = Vec::with_capacity(num_nodes + 1);
    let mut neighbors = Vec::with_capacity(graph.num_edges);
    offsets.push(0);
    for node in &mut graph.inmap {
        neighbors.extend(std::mem::take(&mut node.neighbors));
        offsets.push(neighbors.len());
    }

    write_binary_csr(Path::new(output), &offsets, &neighbors)?;
    println!(
        "{}: {} nodes, {} edges",
        output,
        num_nodes,
        offsets[num_nodes] / 2
    );
    Ok(())
}
