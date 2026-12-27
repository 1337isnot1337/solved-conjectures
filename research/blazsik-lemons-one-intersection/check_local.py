"""Checks the eight-vertex example in local-types.md. The SAT searches reported there are not reproduced here."""
import itertools
# blocks of the 2-(6,3,2) design, points 0..5, s=5 with the 5-cycle 0..4
B = [frozenset((i, (i + 1) % 5, 5)) for i in range(5)]
B += [frozenset((i, (i + 1) % 5, (i + 3) % 5)) for i in range(5)]
S = frozenset(range(6)); g, h = 6, 7
assert len(set(B)) == 10 and all((A in B) != (S - A in B) for A in map(frozenset, itertools.combinations(range(6), 3)))
assert all(sum(p <= A for A in B) == 2 for p in map(frozenset, itertools.combinations(range(6), 2)))
T = [[A | {g} for A in B], [A | {h} for A in B], [frozenset((g, h))]]
assert all(len(E & F) != 1 for t in T for E in t for F in t)
seen = {v: {i for i, t in enumerate(T) for E in t if v in E} for v in range(8)}; assert all(len(x) == 2 for x in seen.values())
def colorable(vs):
    vs = sorted(vs); ed = [E for t in T for E in t if E <= set(vs)]
    return any(all(len({c[vs.index(v)] for v in E}) == 2 for E in ed) for c in itertools.product((0, 1), repeat=len(vs)))
assert not colorable(range(8)); assert all(colorable(set(range(8)) - {v}) for v in range(8))
# no family of sets (>=2 points, no one-point intersections) lies below T0 and contains a pair {g,s}
def below(fixed, edges):
    opts = [[frozenset(q) for r in range(2, len(E) + 1) for q in itertools.combinations(sorted(E), r) if all(len(frozenset(q) & f) != 1 for f in fixed)] for E in edges]
    def rec(i, ch):
        if i == len(opts): return True
        if any(c <= edges[i] for c in ch): return rec(i + 1, ch)
        return any(all(len(o & c) != 1 for c in ch) and rec(i + 1, ch + [o]) for o in opts[i])
    return rec(0, list(fixed))
assert below([], T[0]); assert not any(below([frozenset((g, s))], T[0]) for s in range(6))
print('eight-vertex example verified')
