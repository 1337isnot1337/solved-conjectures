import sys, gzip, numpy as np
src, dst = sys.argv[1], sys.argv[2]
vals = []
with gzip.open(src, 'rt') as f:
    next(f)
    idx_prev = 0
    for line in f:
        i, v = line.split(',')
        i = int(i); 
        assert i == idx_prev + 1
        idx_prev = i
        vals.append(int(v))
a = np.array(vals, dtype=np.uint64)
assert np.all(np.diff(a.astype(np.int64)) >= 2)
a.tofile(dst)
print(len(a), int(a[-1]))
