import numpy as np, sys
from collections import defaultdict
K = int(float(sys.argv[1]))
# sigma via sieve
sig = np.zeros(K + 1, dtype=np.int64)
for d in range(1, K + 1):
    sig[d::d] += d
k = np.arange(K + 1, dtype=np.int64)
v = k * sig
v[0] = -1
order = np.argsort(v, kind='stable')
vs = v[order]
dup = np.nonzero(vs[1:] == vs[:-1])[0]
groups = defaultdict(set)
for i in dup:
    groups[int(vs[i])].update([int(order[i]), int(order[i + 1])])
print('K', K, 'values with >=2 preimages among k<=K:', len(groups))
mult = defaultdict(int)
for n, s in groups.items(): mult[len(s)] += 1
print('multiplicity histogram:', dict(mult))
import pickle
pickle.dump(dict(groups), open('groups_%d.pkl' % K, 'wb'))
