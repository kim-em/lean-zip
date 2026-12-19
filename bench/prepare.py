"""Prepare paired originals and raw DEFLATE streams from local archives."""
import sys
import tarfile
import zipfile
import zlib
from pathlib import Path

root = Path(sys.argv[1])
level = int(sys.argv[2]) if len(sys.argv) > 2 else 6
target = root if level == 6 else root / f"level{level}"


def save(suite, name, data):
    dest = target / suite / Path(name).name
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(data)
    enc = zlib.compressobj(level, zlib.DEFLATED, -15)
    dest.with_suffix(dest.suffix + ".def").write_bytes(enc.compress(data) + enc.flush())


with tarfile.open(root / "can.tar.gz") as corpus:
    for member in corpus:
        if member.isfile():
            save("can", member.name, corpus.extractfile(member).read())
with zipfile.ZipFile(root / "silesia.zip") as corpus:
    for name in corpus.namelist():
        save("sil", name, corpus.read(name))
print(zlib.ZLIB_RUNTIME_VERSION, level)
