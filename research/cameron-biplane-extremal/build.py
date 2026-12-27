"""Build the block system of PROOF.md for given r, lambda and write it as text.

usage: build.py r lam k J seed out [n]     (n points, default all N = (r^4-1)/lam)
Every lemma used by the proof is asserted on the way. Standard library only.
"""
import random, sys, itertools
from collections import defaultdict

r, lam, k, J, seed = map(int, sys.argv[1:6]); out = sys.argv[6]
rng = random.Random(seed)
want = int(sys.argv[7]) if len(sys.argv) > 7 else None
assert all(r % p for p in range(2, r)) and (r - 1) % lam == 0 and r > 2
q = r * r
# F_q = F_r[w]/(w^2 - n) with n a non-square; the element a + b w is a*r + b
n = next(x for x in range(2, r) if pow(x, (r - 1) // 2, r) == r - 1)
def add(x, y): return ((x // r + y // r) % r) * r + (x + y - (x // r + y // r) * r) % r
def mul(x, y):
    a, b, c, d = x // r, x % r, y // r, y % r
    return ((a * c + n * b * d) % r) * r + (a * d + b * c) % r
def power(x, e):
    z = r
    while e:
        if e & 1: z = mul(z, x)
        x = mul(x, x); e >>= 1
    return z
ONE, W = r, 1
ADD = [[add(x, y) for y in range(q)] for x in range(q)]
MUL = [[mul(x, y) for y in range(q)] for x in range(q)]
INV = [0] + [power(x, q - 2) for x in range(1, q)]
Fr = [a * r for a in range(r)]
H = [a * r for a in range(1, r) if pow(a, lam, r) == 1]
assert len(H) == lam
sc = lambda c, v: (MUL[c][v[0]], MUL[c][v[1]])
rep = {}
points = []
for v in itertools.product(range(q), repeat=2):
    if v != (0, 0) and v not in rep:
        for h in H: rep[sc(h, v)] = len(points)
        points.append(v)
N = len(points); assert N == (q * q - 1) // lam
qcls, rcls = {}, {}
for i, v in enumerate(points):
    if i not in qcls:
        c = len(set(qcls.values()))
        for t in range(1, q): qcls[rep[sc(t, v)]] = c
    if i not in rcls:
        c = len(set(rcls.values()))
        for t in Fr[1:]: rcls[rep[sc(t, v)]] = c
Hs = set(H)
type1 = [frozenset(i for i, x in enumerate(points) if ADD[MUL[a[0]][x[0]]][MUL[a[1]][x[1]]] in Hs) for a in points]
Phi = [frozenset(rep[sc(INV[ADD[W][b]], v)] for b in Fr) for v in points]
assert all(len(f) == r for f in Phi)
# spread
N_ = lambda x: power(x, r + 1)
delta = next(d for d in range(1, q) if N_(d) != ONE)
Lin = {c: [(x, MUL[c][ADD[power(x, r)][MUL[delta][x]]]) for x in range(1, q)] for c in range(1, q)}
seen = set()
for vs in Lin.values(): seen.update(vs)
assert len(seen) == (q - 1) ** 2 and all(x and y for x, y in seen)                # Lemma 4(i)
dirs = {}                                                                           # c -> {q-class: vectors}
for c, vs in Lin.items():
    d = defaultdict(list)
    for v in vs: d[qcls[rep[v]]].append(v)
    assert len(d) == r + 1 and all(len(x) == r - 1 for x in d.values())            # Lemma 4(ii)
    dirs[c] = d
for c, e in itertools.combinations(dirs, 2): assert len(dirs[c].keys() & dirs[e].keys()) <= 2   # Lemma 4(iii)
# partitions and repair of conflicts
parts = {}
for c in dirs:
    ds = list(dirs[c]); rng.shuffle(ds)
    parts[c] = [set(ds[i:i + k]) for i in range(0, len(ds), k)]
conf = 0
for c, e in itertools.combinations(dirs, 2):
    com = dirs[c].keys() & dirs[e].keys()
    if len(com) == 2 and any(com <= D for D in parts[c]) and any(com <= D for D in parts[e]):
        conf += 1
        D = next(D for D in parts[c] if com <= D); x = min(com); D.remove(x); parts[c].append({x})
def in_general_position(vecs):
    """no affine line missing 0 has three points of H*vecs"""
    pts = [(sc(h, v), i) for i, v in enumerate(vecs) for h in H]
    for (a, i), (b, j) in itertools.combinations(pts, 2):
        if i == j: continue
        for t in Fr:
            p = (ADD[a[0]][MUL[t][ADD[b[0]][MUL[(r - 1) * r][a[0]]]]], ADD[a[1]][MUL[t][ADD[b[1]][MUL[(r - 1) * r][a[1]]]]])
            if any(p == u for u, l in pts if l not in (i, j)): return False
    return True
T, left = [], set(Fr[1:])
while left:
    t = min(left); T.append(t); left -= {MUL[t][h] for h in H}
type2, used = [], []
extra = 0
for c in parts:
    todo = [sorted(D) for D in parts[c]]
    while todo:
        D = todo.pop(); vecs = []; kept = []
        for d in D:                       # Lemma 5, greedy; for tiny r the bound may fail, then split
            v = next((v for v in dirs[c][d] if in_general_position(vecs + [v])), None)
            if v is None: todo.append([d]); extra += 1
            else: vecs.append(v); kept.append(d)
        for t in T:
            S = [rep[sc(t, v)] for v in vecs]; used += S
            type2.append(frozenset().union(*(Phi[i] for i in S)))
for i, v in enumerate(points):
    if 0 in v: used.append(i); type2.append(Phi[i])
assert sorted(used) == list(range(N))
# traces
s = (r - 1) // lam
l = next(p for p in itertools.count(lam + 1) if p * p >= s and all(p % d for d in range(2, p)))
members = defaultdict(list)
for i in range(N): members[rcls[i]].append(i)
traces = []
for ms in members.values():
    assert len(ms) == s
    xy = dict(zip(ms, itertools.product(range(l), repeat=2)))
    if s == 1: continue
    cur = defaultdict(set)
    for m, (x, y) in xy.items():
        for i in range(1, lam + 1):
            for b in range(l): cur[i, b, (y - i * x * x - b * x) % l].add(m)
    traces += [frozenset(t) for t in cur.values() if len(t) > 1]
    for a, b in itertools.combinations(ms, 2):
        if xy[a][0] == xy[b][0]: traces += [frozenset((a, b))] * lam
label = [rng.randrange(J) for _ in traces]
bad = set()
Z = defaultdict(list)
for t, j in enumerate(label): Z[j].append(t)
tq = [qcls[min(t)] for t in traces]
ev = [0] * 4
for j, ts in Z.items():
    g = defaultdict(list)
    for t in ts: g[tq[t]].append(t)
    for x in g.values():
        if len(x) > 1: bad.update(x); ev[0] += 1
at = defaultdict(lambda: defaultdict(list))
for t, tr in enumerate(traces):
    for p in tr: at[p][label[t]].append(t)
for idx, fam in ((1, type1), (2, type2)):
    for B in fam:
        g = defaultdict(set)
        for p in B:
            for j, ts in at[p].items(): g[j].update(ts)
        for ts in g.values():
            if len({tq[t] for t in ts}) > 2: bad.update(ts); ev[idx] += 1
meet = defaultdict(set)
for p in at:
    for (j, x), (i, y) in itertools.combinations(at[p].items(), 2):
        for a in x:
            for b in y: meet[min(i, j), max(i, j)].add((a, b))
for ps in meet.values():
    if len({tq[a] for a, _ in ps}) > 1:
        ev[3] += 1
        for ab in ps: bad.update(ab)
type3 = [frozenset().union(*(traces[t] for t in ts if t not in bad)) for ts in Z.values()]
type3 = [z for z in type3 if z] + [traces[t] for t in bad]
# general n: delete e whole q-classes and one point from each of f others, drop blocks with at most one point
gone = set()
if want is not None:
    e, f_ = divmod(N - want, (q - 1) // lam)
    assert 0 <= N - want and e + f_ <= q + 1
    by = defaultdict(list)
    for i in range(N): by[qcls[i]].append(i)
    for c in range(e): gone.update(by[c])
    for c in range(e, e + f_): gone.add(rng.choice(by[c]))
    assert len(gone) == N - want
    type1, type2, type3 = ([y for y in (x - gone for x in fam) if len(y) > 1] for fam in (type1, type2, type3))
    assert min(map(len, type1 + type2)) > lam
# repeated blocks: add a new point to all copies but one
count = defaultdict(list)
for i, b in enumerate(type3): count[b].append(i)
fresh = set(range(N)) - gone; rep_blocks = 0
for b, idx in count.items():
    if len(idx) == 1: continue
    assert len(b) == 2 and len({rcls[p] for p in b}) == 1
    near = set().union(*(c for c in type3 if len(c) == 3 and b < c))
    for i in idx[1:]:
        z = next(z for z in fresh if rcls[z] != rcls[min(b)] and z not in near)
        fresh.remove(z); type3[i] = b | {z}; rep_blocks += 1
with open(out, 'w') as f:
    name = {p: i for i, p in enumerate(p for p in range(N) if p not in gone)}
    print(len(name), lam, file=f)
    for b in type1 + type2 + type3: print(*sorted(name[p] for p in b), file=f)
print(f'r={r} lambda={lam} N={N} n={N - len(gone)} types={len(type1)},{len(type2)},{len(type3)} conflicts={conf} splits={extra} '
      f'traces={len(traces)} bad={len(bad)} events={ev} repeated={rep_blocks}')
