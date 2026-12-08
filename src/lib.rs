pub mod pinning_arrays;

use clap::error::ErrorKind;
use clap::{CommandFactory, Parser, ValueEnum};
use core_affinity::CoreId;
use libc::{cpu_set_t, sched_setaffinity, CPU_SET, CPU_SETSIZE, CPU_ZERO};
use std::fmt::Display;
use std::fs::{File, OpenOptions};
use std::io::{self, BufWriter, Read, Write};
use std::mem::zeroed;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};

pub fn read_binary_csr(path: &Path) -> io::Result<(Vec<u32>, Vec<u32>)> {
    let mut file = File::open(path)
        .map_err(|e| io::Error::new(e.kind(), format!("{}: {}", path.display(), e)))?;

    let mut bytes = Vec::new();
    file.read_to_end(&mut bytes)?;

    let mut pos = 0;

    if bytes.len() < pos + 8 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "File too short"));
    }

    let num_nodes = u32::from_le_bytes(
        bytes[pos..pos + 4]
            .try_into()
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "Invalid num_nodes"))?,
    ) as usize;
    pos += 4;

    let num_edges = u32::from_le_bytes(
        bytes[pos..pos + 4]
            .try_into()
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "Invalid num_edges"))?,
    ) as usize;
    pos += 4;

    let offsets_byte_len = (num_nodes + 1) * 4;
    let neighbors_byte_len = num_edges * 4;

    if pos + offsets_byte_len + neighbors_byte_len > bytes.len() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "File too short for data",
        ));
    }

    let offsets = bytes[pos..pos + offsets_byte_len]
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
        .collect::<Vec<u32>>();
    pos += offsets_byte_len;

    let neighbors = bytes[pos..pos + neighbors_byte_len]
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
        .collect::<Vec<u32>>();

    Ok((offsets, neighbors))
}

// metodo che prende in input un file su cui scrivere e ci scrive il grafo in formato csr binario
// {V:u32, E:u32, offsets: [u32; V+1], neighbors: [u32; E]}
pub fn write_binary_csr(path: &Path, offsets: &[usize], neighbors: &[usize]) -> io::Result<()> {
    let num_nodes = offsets.len() - 1;

    // massimo numero di nodi e archi per il formato binario CSR (u32)
    if num_nodes > u32::MAX as usize || offsets[num_nodes] > u32::MAX as usize {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!(
                "graph too large for the u32 binary CSR format: {} nodes, {} adjacency entries (max {} each)",
                num_nodes,
                offsets[num_nodes],
                u32::MAX
            ),
        ));
    }

    let file = OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .open(path)?;
    let mut writer = BufWriter::new(file);

    // Write num_nodes and num_edges as u32 (4 bytes each)
    writer.write_all(&(num_nodes as u32).to_le_bytes())?;
    writer.write_all(&(offsets[num_nodes] as u32).to_le_bytes())?;

    // Write offsets as u32 (4 bytes each)
    for offset in offsets {
        writer.write_all(&(*offset as u32).to_le_bytes())?;
    }

    // Write neighbors as u32 (4 bytes each)
    for neighbor in neighbors {
        writer.write_all(&(*neighbor as u32).to_le_bytes())?;
    }
    writer.flush()
}

pub fn graph_name(path: &Path) -> String {
    path.file_stem()
        .unwrap_or(path.as_os_str())
        .to_string_lossy()
        .into_owned()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum PinMode {
    Noht,
    Ht,
    Worstpin,
    Nopin,
}

impl PinMode {
    pub fn label(self) -> &'static str {
        match self {
            PinMode::Noht => "NOHT",
            PinMode::Ht => "HT",
            PinMode::Worstpin => "WORSTPIN",
            PinMode::Nopin => "NOPIN",
        }
    }

    fn table(self) -> Option<&'static [usize; 128]> {
        match self {
            PinMode::Noht => Some(&pinning_arrays::SAME_CLUSTER_NO_HYPERTHREADING),
            PinMode::Ht => Some(&pinning_arrays::SAME_CLUSTER_WITH_HYPERTHREADING),
            PinMode::Worstpin => Some(&pinning_arrays::WORST_CONFIG),
            PinMode::Nopin => None,
        }
    }
}

static PIN_WARNING_SHOWN: AtomicBool = AtomicBool::new(false);

pub fn pin_current_thread(mode: PinMode, tid: usize) {
    let Some(table) = mode.table() else {
        return;
    };
    let core = table[tid];
    let available = core_affinity::get_core_ids().unwrap_or_default();
    if available.iter().any(|c| c.id == core) {
        core_affinity::set_for_current(CoreId { id: core });
    } else if !PIN_WARNING_SHOWN.swap(true, Ordering::Relaxed) {
        eprintln!(
            "attenzione: pinning {} non applicato, il core {} (thread {}) non esiste su questa macchina",
            mode.label(),
            core,
            tid
        );
    }
}

/// Imposta l'affinità del thread corrente a tutti i core
/// rappresentabili dalla cpu_set_t (verranno poi filtrati dal kernel).
pub fn unpin_current_thread() {
    unsafe {
        let mut cpuset: cpu_set_t = zeroed();

        // Inizializza la maschera vuota
        CPU_ZERO(&mut cpuset);

        // Aggiunge incrementalmente tutti i core rappresentabili
        for cpu_id in 0..CPU_SETSIZE {
            CPU_SET(cpu_id as usize, &mut cpuset);
        }

        // Applica la maschera al thread corrente
        let ret = sched_setaffinity(
            0, // 0 = thread corrente
            std::mem::size_of::<cpu_set_t>(),
            &cpuset as *const cpu_set_t,
        );

        assert!(ret == 0, "sched_setaffinity fallita");
    }
}

#[derive(Parser, Debug)]
pub struct Args {
    #[arg(help = "Grafo in formato CSR binario (output di prepare_graphs)")]
    pub graph: PathBuf,

    #[arg(short, long, default_value_t = 8, help = "Numero di thread")]
    pub threads: usize,

    #[arg(
        long,
        value_name = "FILE",
        help = "Scrive la coreness dei nodi nel file (riga i = nodo i)"
    )]
    pub output: Option<PathBuf>,

    #[arg(
        long,
        value_name = "FILE",
        help = "Scrive nel file le misure per iterazione"
    )]
    pub measure: Option<PathBuf>,

    #[arg(long, value_enum, ignore_case = true, default_value_t = PinMode::Nopin, help = "Pinning dei thread sui core di Titanic")]
    pub pin: PinMode,
}

impl Args {
    pub fn validate<C: CommandFactory>(&self) {
        if self.threads == 0 {
            C::command()
                .error(ErrorKind::ValueValidation, "--threads deve essere almeno 1")
                .exit();
        }
        if self.pin != PinMode::Nopin && self.threads > 128 {
            C::command()
                .error(
                    ErrorKind::ValueValidation,
                    "con --pin si possono usare al massimo 128 thread",
                )
                .exit();
        }
    }
}

pub fn parse_args() -> Args {
    let args = Args::parse();
    args.validate::<Args>();
    args
}

pub fn write_coreness<T: Display>(
    path: &Path,
    values: impl IntoIterator<Item = T>,
) -> io::Result<()> {
    let mut writer = BufWriter::new(File::create(path)?);
    for value in values {
        writeln!(writer, "{}", value)?;
    }
    writer.flush()
}

pub const MEASURE_HEADER: &str =
    "algorithm,graph,num_nodes,num_edges,iteration,total_error,max_error,active_nodes,work_done";

pub fn create_measure_file(path: &Path) -> io::Result<BufWriter<File>> {
    let mut writer = BufWriter::new(File::create(path)?);
    writeln!(writer, "{}", MEASURE_HEADER)?;
    Ok(writer)
}
