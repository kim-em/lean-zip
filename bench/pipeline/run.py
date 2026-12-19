"""Usage: python3 bench/pipeline/run.py LEVEL ROUNDS VARIANTS OUT.csv"""
from pathlib import Path
import subprocess
import sys

level, rounds, variants, output = sys.argv[1:]
root = Path("../data")
if level != "6":
    root /= "level" + level
suites = ["can", "sil"]
paths = sorted(p for name in suites for p in (root/name).iterdir()
               if p.is_file() and p.suffix != ".def")
assert len(paths) == 23
with open(output, "w") as dest:
    subprocess.run([".lake/build/bin/pipelineBench", rounds, variants, *paths],
                   stdout=dest, check=True)
