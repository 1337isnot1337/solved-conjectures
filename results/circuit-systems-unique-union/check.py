"""Exact check of the theorems on circuit systems on small matroids. Standard library only.

A matroid with a circuit system C_1..C_g is binary, and the C_i form a basis of its circuit space.
So the dual matroid is given by the vectors I(e) in F_2^g. The program goes through sets of such
vectors: all of them for corank at most 4, random ones for corank 5 and 6.

usage: check.py SECONDS SEED | check.py --control
"""
import random, sys, time

def fail(m):
    print('FAIL:', m); sys.exit(1)

def rank(vs):
    b = {}
    for x in vs:
        while x:
            k = x.bit_length()
            if k in b: x ^= b[k]
            else: b[k] = x; break
    return len(b)

def pop(x): return bin(x).count('1')

def study(E, g, stats, limit=2):
    """E: list of distinct nonzero vectors that span F_2^g. A set X of elements is dependent in M
    exactly when the elements outside X do not span."""
    full = (1 << g) - 1
    for i in range(g):                       # each C_i must be a circuit
        if rank([e for e in E if not e >> i & 1]) != g - 1: return
        # its complement must be a flat of the dual; it is the whole hyperplane x_i = 0, so it is
    C = [None] * (full + 1)
    for S in range(1, full + 1):
        out = [e for e in E if pop(e & S) != 1]
        if rank(out) == g: return            # C_S is independent
        C[S] = frozenset(e for e in E if pop(e & S) == 1)
    stats['systems'] += 1
    circuits = set()                         # cocircuits of the vector configuration
    for S in range(1, full + 1):
        if rank([e for e in E if not pop(e & S) & 1]) == g - 1:
            circuits.add(frozenset(e for e in E if pop(e & S) & 1))
    for D in circuits:                       # Theorem 2
        reps = [S for S in range(1, full + 1) if C[S] == D]
        stats['circuits'] += 1
        if len(reps) != 1: fail(f'circuit with {len(reps)} representations: {sorted(E)} {sorted(D)}')
        if any(pop(e & reps[0]) > limit for e in E): fail(f'an element in too many circuits: {sorted(E)} S={reps[0]}')
    if C[full] in circuits:                  # Theorems 1 and 3
        stats['theorem1'] += 1
        if any(pop(e) > limit for e in E): fail(f'Theorem 1 fails: {sorted(E)}')
        bonds = set()
        for S in range(1, full + 1):         # minimal edge cuts of the graph on 0..g
            if side(E, S, g) and side(E, full ^ S | 1 << g, g): bonds.add(C[S])
        if bonds != circuits: fail(f'not cographic: {sorted(E)}')

def side(E, S, g):
    """is the vertex set S (bit g stands for the vertex 0) connected in the graph?"""
    seen = S & -S
    while True:
        new = seen
        for e in E:
            f = e if pop(e) == 2 else e | 1 << g
            if f & S == f and f & new: new |= f
        if new == seen: return seen == S
        seen = new

def question76():
    sets = [{1, 2}, {1, 3}, {1, 4}, {2, 5}, {2, 6}]
    uu = lambda T: {x for x in range(1, 7) if sum(x in s for s in T) == 1}
    for S in range(1, 32):
        if len(uu([sets[i] for i in range(5) if S >> i & 1])) < 2: fail('Example 6.8 is not a circuit system')
    if not uu(sets) == uu(sets[1:]) == {3, 4, 5, 6}: fail('Question 7.6 example')

def main():
    a = sys.argv[1:]
    stats = dict(systems=0, circuits=0, theorem1=0)
    if a == ['--control']:                   # claims at most one circuit per element, which is false
        study([1, 2, 3], 2, stats, limit=1); print('control was not detected'); return
    try: sec, seed = float(a[0]), int(a[1])
    except (IndexError, ValueError): sys.exit(__doc__)
    if not 0 < sec < 1e6: sys.exit('SECONDS must be positive and finite')
    question76()
    for g in (1, 2, 3, 4):                   # complete
        V = range(1, 1 << g)
        for m in range(1, 1 << len(V)):
            E = [v for v in V if m >> v - 1 & 1]
            if len(E) >= g and rank(E) == g: study(E, g, stats)
        print(f'corank {g}: complete, so far {stats}', flush=True)
    rng = random.Random(seed); end = time.time() + sec
    for g in (5, 6):
        before = dict(stats); stop = time.time() + (end - time.time()) / (7 - g)
        while time.time() < stop:
            E = set(1 << i for i in range(g) if rng.random() < .5)
            for _ in range(rng.randrange(g - 1, g + 5)):
                E.add(sum(1 << i for i in rng.sample(range(g), rng.choice((2, 2, 2, 2, 3, 3, 4)))))
            if rank(E) == g: study(sorted(E), g, stats)
        new = {k: stats[k] - before[k] for k in stats}
        if not all(new.values()): fail(f'no case tested for corank {g}; use more time')
        print(f'corank {g}: random, {new}', flush=True)
    print('all checks passed')

main()
