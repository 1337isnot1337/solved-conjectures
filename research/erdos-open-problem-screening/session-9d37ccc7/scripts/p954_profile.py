import numpy as np, sys
a = np.load(sys.argv[1]); X = int(float(sys.argv[2]))
a = a[a <= X]
pos = a[1:]  # positive elements
r = np.zeros(X + 1, dtype=np.int32)
r[pos] += 1  # pairs (0, j)
for i, ai in enumerate(pos):
    s = ai + pos[i:]
    s = s[s <= X]
    if len(s) == 0: break
    np.add.at(r, s, 1) if False else None
    r[s] += 1   # s distinct within one i
E = np.cumsum(r.astype(np.int64) - 1); E[0] = 0  # E(x) = C(x) - x, C(0)=0 -> careful
# C(x) = sum_{t<=x} r[t], t from 1; E(x) = C(x) - x
C = np.cumsum(r.astype(np.int64)); E = C - np.arange(X + 1)
print('min E', E[1:].min(), 'max E', E.max(), 'at', int(np.argmax(E)))
np.save(sys.argv[3], E)
