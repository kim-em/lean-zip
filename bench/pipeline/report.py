"""Read only completed paired runs. Normalize by uncompressed bytes."""
import csv
from collections import defaultdict
from statistics import median
import sys


def report(source):
    samples = defaultdict(dict)
    sizes, keys = {}, {}
    with open(source) as f:
        for path, size, v, rep, n, ns in csv.reader(f):
            assert int(size) == sizes.setdefault(path, int(size))
            keys[v] = True
            record = samples[path, v]
            assert rep not in record
            record[rep] = int(ns) / (1e9 * int(n))
    assert len(samples) == len(sizes)*len(keys)
    assert len({frozenset(r) for r in samples.values()}) == 1
    print(source, len(sizes), "files,", len(next(iter(samples.values()))), "rounds")
    print("variant          can      sil    total    vs base")

    def speed(v, suite=""):
        paths = [p for p in sizes if suite in p]
        if not paths: return None
        return sum(sizes[p] for p in paths) / 2**20 / sum(
            median(samples[p, v].values()) for p in paths)
    for v in keys:
        x = speed(v)
        relative = f"{x/speed('base')-1:+10.2%}"
        cols = [speed(v, suite) for suite in ("/can/", "/sil/")]
        parts = " ".join(f"{value:8.1f}" if value else "       -" for value in cols)
        print(f"{v:13} {parts} {x:8.1f} {relative}")


for filename in sys.argv[1:]:
    report(filename)
