# fasterk: parallel and distributed k-core decomposition

Repo pulita, scusate il ritardo

| Nome | Source | Descrizione |
|---|---|---|
| `fastk` | [src/bin/fastk.rs](src/bin/fastk.rs) | Algoritmo fastk della tesi |
| `fasterk` | [src/bin/fasterk.rs](src/bin/fasterk.rs) | Algoritmo nuovo che usa lo stability index |
| `prepare_graphs` | [src/bin/prepare_graphs.rs](src/bin/prepare_graphs.rs) | Trasforma grafi da formato testuali (con prima riga contenente n e m) in formato CSR binario (riduce tempi di lettura di ~80%) |

## Build

Nella cartella fasterk

```bash
cargo build --release
```

## Run

Nella cartella fasterk

```bash
./target/release/fasterk graphfilename [--measure outfile] [--output outfile] [--pin PIN_MODE]
```
Il file in input deve essere in formato csr binario non orientato (ogni arco orientato deve avere l'inverso), senza cappi e senza archi duplicati. ```prepare_graphs``` trasforma file da formato testuale (con prima riga "n m" e commenti preceduti da '#') in formato csr binario accettato dai due algoritmi.
Le opzioni:
1. --measure: misura iterazioni, work, errore massimo, errore medio, nodi attivi, etc. e lo scrive nell'output file fornito
2. --output: scrive coreness nel file fornito
3. --pin: permette di pinnare i thread secondo una delle seguenti policies: NOHT, HT, WORSTPIN, NOPIN. Funziona su Titanic, undefined behaviour per altre architetture. 