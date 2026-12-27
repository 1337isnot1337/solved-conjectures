# Finite check of the statement: an origin-symmetric convex lattice set K is determined by |K|
# and the numbers g_K(u) = |K n (K+u)| for u outside 2Z^n.
# Every origin-symmetric convex lattice set in the box [-b1,b1] x ... x [-bn,bn] is generated
# by repeatedly dropping an antipodal pair of vertices. Primitive data are compared as a control.
# Usage: python3 check_even.py b1 b2 [b3]
import itertools
import sys
import time
from collections import defaultdict
from functools import reduce
from math import gcd

import numpy as np

b = [int(s) for s in sys.argv[1:]]
n = len(b)
t0 = time.time()
box = [p for p in itertools.product(*[range(-k, k + 1) for k in b])]
index = {p: i for i, p in enumerate(box)}
half = [p for p in box if p > (0,) * n]          # one point of every antipodal pair
diffs = {tuple(x - y for x, y in zip(p, q)) for p in box for q in box} - {(0,) * n}


def primitive(v):
    g = reduce(gcd, v)
    v = tuple(x // g for x in v)
    return max(v, tuple(-x for x in v))


dirs = sorted({primitive(d) for d in diffs})
if n == 2:
    normals = {primitive((-d[1], d[0])) for d in dirs}
else:
    normals = set()
    for p, q in itertools.combinations(dirs, 2):
        c = (p[1] * q[2] - p[2] * q[1], p[2] * q[0] - p[0] * q[2], p[0] * q[1] - p[1] * q[0])
        normals.add(primitive(c))
# A vertex is exposed by a functional near a facet normal, so test closure instead:
# K is convex iff every box point satisfying all supporting inequalities lies in K.
W = np.array(sorted(normals), dtype=np.int32)
H = np.array(half, dtype=np.int32)
V = np.abs(W @ H.T)                              # |w.x| for every normal and half point


def closed(mask):
    if not mask.any():
        return True
    s = V[:, mask].max(axis=1)
    return bool(((V <= s[:, None]).all(axis=0) == mask).all())


# Lower-dimensional sets need functionals that vanish on their span. These are among the
# normals, since the box spans the space.
full = np.ones(len(half), dtype=bool)
seen = {full.tobytes()}
layer, sets = [full], [full]
while layer:
    nxt = []
    for k in layer:
        for i in np.flatnonzero(k):
            j = k.copy()
            j[i] = False
            key = j.tobytes()
            if key not in seen and closed(j):
                seen.add(key)
                nxt.append(j)
    sets += nxt
    layer = nxt

us = [d for d in diffs if d > (0,) * n]
even = np.array([all(x % 2 == 0 for x in u) for u in us])
prim = np.array([reduce(gcd, u) == 1 for u in us])
pairs = []                                       # index pairs (x, x+u)
for u in us:
    pairs.append(np.array([(index[p], index[tuple(x + y for x, y in zip(p, u))]) for p in box
                           if tuple(x + y for x, y in zip(p, u)) in index]).T)
pos = np.array([index[p] for p in half])
neg = np.array([index[tuple(-x for x in p)] for p in half])
origin = index[(0,) * n]
odd_groups, prim_groups = defaultdict(list), defaultdict(list)
for k in sets:
    z = np.zeros(len(box), dtype=bool)
    z[origin] = True
    z[pos[k]] = True
    z[neg[k]] = True
    g = np.array([np.count_nonzero(z[p[0]] & z[p[1]]) for p in pairs], dtype=np.int16)
    size = int(z.sum())
    odd_groups[size, g[~even].tobytes()].append(k)
    prim_groups[size, g[prim].tobytes()].append((k, g))
clash = [v for v in odd_groups.values() if len(v) > 1]
known = [v for v in prim_groups.values() if len(v) > 1]
print("box", b, "sets", len(sets), "| coincidences outside 2Z^n:", len(clash),
      "| groups with equal primitive data:", [(len(v), 1 + 2 * int(v[0][0].sum())) for v in known][:6],
      "| seconds", round(time.time() - t0, 1))
for v in known[:2]:
    (k, g), (l, h) = v[:2]
    print("  first differing vectors:", [us[i] for i in np.flatnonzero(g != h)][:6])
