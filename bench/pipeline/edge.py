"""Time the 16 KiB boundary and a same-size control with the paired harness."""
from pathlib import Path
import random
import subprocess
import tempfile
import zlib

bench = Path(".lake/build/bin/pipelineBench").resolve()
with tempfile.TemporaryDirectory() as tmp:
    samples = {f"run{n}": b"a" * n for n in (16383, 16384, 16385)}
    rng = random.Random(29123)
    samples["alphabet16384"] = bytes(b % 16 for b in rng.randbytes(16384))
    for name, data in samples.items():
        enc = zlib.compressobj(6, zlib.DEFLATED, -15)
        Path(tmp, name).write_bytes(data)
        Path(tmp, name + ".def").write_bytes(enc.compress(data) + enc.flush())
    subprocess.run([bench, "6", "all", *samples], cwd=tmp, check=True)
