"""Make a deterministic, little-endian stream of test records on stdout."""
import random,struct,sys,zlib
r=random.Random(20261219)
for i in range(512):
    size=[0,1,2,8,298,299,300,301,512,2048,4096,32768,66000][i%13]
    if i >= 256: size=[16383,16384,16385,32768,65536,100000][i%6]
    period=[1,2,3,7,8,9,17,127,255,257,1024][i%11]
    unit=r.randbytes(period)
    data=(unit*(size//period+1))[:size]
    if i%3==1: data=bytes(r.choices(range(17), k=size))
    if i%3==2: data=r.randbytes(size)
    z=zlib.compressobj([0,1,6,9][i%4],zlib.DEFLATED,-15,8,
        [zlib.Z_DEFAULT_STRATEGY,zlib.Z_FIXED,zlib.Z_RLE,zlib.Z_HUFFMAN_ONLY,zlib.Z_FILTERED][i%5])
    mid=size//2
    raw=z.compress(data[:mid])
    if i%7==0: raw+=z.flush(zlib.Z_SYNC_FLUSH)
    raw+=z.compress(data[mid:])+z.flush()
    sys.stdout.buffer.write(struct.pack('<II',size,len(raw))+data+raw)
