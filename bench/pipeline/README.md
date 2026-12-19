# Exact-size raw DEFLATE benchmark

From the repository root, choose an empty data directory at `../data`.
The commands below use the Canterbury and Silesia archives. Verify their
checksums before preparing the 23 raw zlib level-6 streams.

```sh
mkdir -p ../data
curl -fsSL https://corpus.canterbury.ac.nz/resources/cantrbry.tar.gz -o ../data/can.tar.gz
curl -fsSL https://sun.aei.polsl.pl/~sdeor/corpus/silesia.zip -o ../data/silesia.zip
shasum -a 256 -c bench/archives.sha256
python3 bench/prepare.py ../data 6
lake build pipelineBench
python3 bench/cases.py > ../cases.bin
export LEAN_ABORT_ON_PANIC=1
.lake/build/bin/pipelineBench check ../cases.bin
python3 bench/pipeline/run.py 6 6 base,current,combined ../rerun.csv
python3 bench/pipeline/report.py ../rerun.csv
```

The [harness](../../PipelineBench.lean) runs the three implementations in
one process. It checks decoded bytes and the ending offset before timing,
then rotates and reverses the order across six rounds. Each timed call
includes allocation, dynamic table construction and decoding. File I/O
and compression are excluded. Throughput is total uncompressed MiB divided
by the sum of the per-file median times per decode. The CSV fields are
path, decoded byte count, variant, round, repetitions and elapsed nanoseconds.

The comparison uses `maxOutputSize = sizeHint = original length`.
`base` is inflateRawFastU, `current` is inflateRawPipeline, and `combined`
is inflateRawPipelineBulk. These corpora were also used during tuning.
See the [proof guide](HOT.md) for the input and output guarantees.

## Design

The 11-bit root table encodes two literals or a whole short match when
possible. A split entry handles lengths that need a separate distance
lookup. Long codes fall back to the canonical tables. The loop fetches
the next entry before writing the current one and may execute it before
refilling. Wide writes can change bytes beyond the committed prefix.
The optional bulk path copies stored payloads directly into the output.

The table and dispatch design draws on Anthropic's Rattle
[tables.rt](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/zlib/inflate/src/tables.rt)
and [symbols.rt](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/zlib/inflate/src/symbols.rt).
See [upstream credits](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/NOTICE).
This Lean implementation keeps lean-zip's wide reader, subtables, block
parser and tail decoder.

## Local run

[Raw timings](results.csv) on Apple M4 Pro, macOS arm64, Lean v4.38.0-rc2,
zlib 1.2.12 level 6. Values are decoded MiB/s.

| Variant | Canterbury | Silesia | Combined | Gain over base |
|---|---:|---:|---:|---:|
| base | 536.9 | 457.4 | 458.3 | |
| current | 842.6 | 668.7 | 670.5 | 46.30% |
| combined | 843.3 | 668.8 | 670.6 | 46.33% |

The two fused variants are effectively tied here. This sample does not
establish an independent speedup from bulk copies.
