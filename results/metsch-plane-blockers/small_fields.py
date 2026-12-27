#!/usr/bin/env python3
"""Finite checks for q=2 and q=3 in README.md, Section 6.  Needs numpy and python-sat.

  small_fields.py colorings3   colorings of PG(3,3) with two colors on one point
  small_fields.py colorings2   all colorings of PG(3,2) with many complete lines, up to symmetry
  small_fields.py lines2       no 121 lines of PG(5,2) meet every plane, for each coloring found by colorings2
An optional second argument names the SAT solver (default cadical195).
"""
import itertools
import sys

import numpy as np
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver

SOLVER = sys.argv[2] if len(sys.argv) > 2 else "cadical195"


class CNF:
    def __init__(self, top):
        self.top, self.clauses = top, []

    def count(self, lits, op, k):
        make = CardEnc.atleast if op == ">=" else CardEnc.atmost
        f = make(lits=lits, bound=k, top_id=self.top, encoding=EncType.totalizer)
        self.top = max(self.top, f.nv)
        self.clauses += f.clauses

    def solve(self):
        with Solver(name=SOLVER, bootstrap_with=self.clauses) as s:
            return set(x for x in s.get_model() if x > 0) if s.solve() else None


def report(name, found, expected):
    print(f"{name}: {'satisfiable' if found else 'unsatisfiable'}", flush=True)
    assert bool(found) == expected, name


# ---------------------------------------------------------------- q = 3
def norm3(v):
    lead = next(x for x in v if x)
    return tuple(lead * x % 3 for x in v)          # 1 and 2 are their own inverses


def points3(k):
    return [v for v in itertools.product(range(3), repeat=k) if any(v) and norm3(v) == v]


def colorings3():
    pts = points3(4)
    at = {p: i for i, p in enumerate(pts)}
    line = lambda a, b: tuple(sorted([at[a]] + [at[norm3(tuple((y + t * x) % 3 for x, y in zip(a, b)))] for t in range(3)]))
    lines = sorted({line(a, b) for a, b in itertools.combinations(pts, 2)})
    number = {l: i for i, l in enumerate(lines)}
    planes = [[i for i, p in enumerate(pts) if sum(x * y for x, y in zip(p, f)) % 3 == 0] for f in pts]
    in_plane = [[l for l in lines if set(l) <= set(P)] for P in planes]
    assert (len(pts), len(lines)) == (40, 130) and all(len(P) == 13 == len(m) for P, m in zip(planes, in_plane))
    X = lambda p, c: 1 + 4 * p + c                 # point p has a mark of color c
    C = lambda l: 161 + number[l]                  # line l is complete

    def base(v):
        """v has the marks 0 and 1, every color has at least 9 marks, at least 82 complete lines"""
        f = CNF(290)
        for p in range(40):
            if p == v:
                f.clauses += [[X(p, 0)], [X(p, 1)], [-X(p, 2)], [-X(p, 3)]]
            else:
                f.clauses.append([X(p, c) for c in range(4)])
                f.clauses += [[-X(p, c), -X(p, d)] for c in range(4) for d in range(c)]
        f.clauses += [[-C(l)] + [X(p, c) for p in l] for l in lines for c in range(4)]
        for c in range(4):
            f.count([X(p, c) for p in range(40)], ">=", 9)
        f.count([C(l) for l in lines], ">=", 82)
        return f

    # The lines through p=(1,0,0,0) are the points of PG(2,3), and v=(0,1,0,0) gives the point (1,0,0).
    # Four-sets of these lines up to the maps fixing p and v.
    pl = points3(3)
    pos = {z: i for i, z in enumerate(pl)}
    maps = set()
    for r1 in itertools.product(range(3), repeat=3):
        for r2 in itertools.product(range(3), repeat=3):
            if (r1[1] * r2[2] - r1[2] * r2[1]) % 3:
                maps.add(tuple(pos[norm3(tuple((z[0] * (k == 0) + z[1] * r1[k] + z[2] * r2[k]) % 3 for k in range(3)))] for z in pl))
    left, reps = set(itertools.combinations(range(13), 4)), []
    while left:
        T = min(left)
        reps.append(T)
        left -= {tuple(sorted(g[i] for i in T)) for g in maps}
    p, v = at[1, 0, 0, 0], at[0, 1, 0, 0]
    through = [line((1, 0, 0, 0), (0,) + z) for z in pl]
    print("orbits of four lines through p:", len(reps))

    def cube(T):
        f = base(v)
        f.clauses += [[C(through[z])] for z in range(13) if z not in T]
        return f

    control = 0
    for n, T in enumerate(reps):
        f = cube(T)                                # (a) color 2 has at most 10 points and contains no plane minus a line
        f.clauses.append([X(p, 2)])
        f.count([X(x, 2) for x in range(40)], "<=", 10)
        control += f.solve() is not None
        f.clauses += [[-X(x, 2) for x in P if x not in l] for P, m in zip(planes, in_plane) for l in m]
        report(f"q=3 (a) {n}", f.solve(), False)
        f = cube(T)                                # (b) the colors have 9, 10, 11, 11 marks
        f.clauses.append([X(p, 0)])
        for c, k in enumerate((9, 10, 11, 11)):
            f.count([X(x, c) for x in range(40)], "<=", k)
            f.count([X(x, c) for x in range(40)], ">=", k)
        report(f"q=3 (b) {n}", f.solve(), False)
    report("q=3 control for (a), without the condition on planes", control, True)
    P0, a = planes[0], in_plane[0][0]              # (c) color 2 contains P0 minus a, but the coloring is not a pencil coloring
    others = [P for P in planes if set(a) <= set(P) and P != P0]
    for name, w in (("v on a", a[0]), ("v off the plane", min(set(range(40)) - set(P0)))):
        f = base(w)
        f.clauses += [[X(x, 2)] for x in P0 if x not in a]
        report(f"q=3 control for (c), {name}", f.solve(), True)
        for perm in itertools.permutations((0, 1, 3)):
            f.clauses.append([-C(a)] + [-X(x, c) for P, c in zip(others, perm) for x in P if x not in a])
        report(f"q=3 (c) {name}", f.solve(), False)


# ---------------------------------------------------------------- q = 2, vectors are integers and addition is xor
QLINES = sorted({tuple(sorted((a, b, a ^ b))) for a in range(1, 16) for b in range(1, 16) if a != b})


def orbits2(codes, fixed_point):
    """Orbits of colorings (tuples of 15 color sets) under linear maps, fixing the point 1 if required, and color permutations."""
    gens = []
    for i in range(4):
        for j in range(4):
            if i != j and not (fixed_point and i == 0):
                gens.append([w ^ ((w >> i & 1) << j) for w in range(1, 16)])      # e_i -> e_i + e_j
    codes, reps = set(codes), []
    while codes:
        start = min(codes)
        orbit, todo = {start}, [start]
        while todo:
            c = todo.pop()
            images = [tuple(c[g[w] - 1] for w in range(15)) for g in gens]
            images += [tuple(tuple(sorted(s[x] for x in m)) for m in c) for s in ((1, 0, 2), (0, 2, 1))]
            for d in images:
                if d not in orbit:
                    orbit.add(d)
                    todo.append(d)
        reps.append((start, len(orbit & codes)))
        codes -= orbit
    return reps


def colorings2(show=True):
    out = {}
    tail = np.array(list(itertools.product((1, 2, 4), repeat=9)), dtype=np.uint8)          # points 7..15
    for two in (False, True):
        found, best = [], 0
        for head in itertools.product((1, 2, 4), repeat=5):                                # points 2..6
            col = {1: 3 if two else 1}                                                     # point 1: colors {0,1}, or color 0
            col.update({i + 2: c for i, c in enumerate(head)})
            col.update({i + 7: tail[:, i] for i in range(9)})
            R = sum(((col[a] | col[b] | col[c]) == 7).astype(int) if not isinstance(col[a] | col[b] | col[c], int)
                    else int((col[a] | col[b] | col[c]) == 7) for a, b, c in QLINES)
            size = [sum(((col[w] >> k) & 1).astype(int) if not isinstance(col[w], int) else col[w] >> k & 1 for w in col) for k in range(3)]
            ok = np.minimum(np.minimum(size[0], size[1]), size[2]) >= (4 if two else 3)
            best = max(best, int(np.max(np.where(ok, R, 0))))
            for t in np.nonzero(ok & (R >= (18 if two else 17)))[0]:
                full = [col[w] if isinstance(col[w], int) else int(col[w][t]) for w in range(1, 16)]
                found.append(tuple(tuple(k for k in range(3) if m >> k & 1) for m in full))
        reps = orbits2(found, two)
        out[two] = reps
        if show:
            print("two colors on point 1" if two else "one mark per point", "- largest R:", best, "- colorings kept:", len(found), "- orbits:", len(reps))
            for c, n in reps:
                print("  ", "".join("(01)" if len(m) == 2 else str(m[0]) for m in c), n)
    assert [n for _, n in out[False]] == [420] and len(out[True]) == 9
    c = out[False][0][0]                           # the single orbit consists of pencil colorings
    axes = [L for L in QLINES if len({c[w - 1] for w in L}) == 3
            and all(len({c[(w ^ x) - 1] for x in (0,) + L}) == 1 for w in range(1, 16) if w not in L)]
    assert len(axes) == 1
    return [c for c, _ in out[False] + out[True]]


def lines2():
    pts = range(1, 64)                             # quotient vector * 4 + vector of l, l = {1,2,3}
    lines = sorted({tuple(sorted((a, b, a ^ b))) for a in pts for b in pts if a != b})
    var = {L: i + 1 for i, L in enumerate(lines)}
    planes = {frozenset((a, b, c, d, a ^ d, b ^ d, c ^ d)) for a, b, c in lines for d in pts if d not in (a, b, c)}
    assert (len(lines), len(planes)) == (651, 1395)
    skew = {L: [] for L in QLINES}
    for L in lines:
        if min(L) > 3 and len({x >> 2 for x in L}) == 3:
            skew[tuple(sorted(x >> 2 for x in L))].append(var[L])
    assert all(len(K) == 16 for K in skew.values())

    def model(coloring, limit):
        f = CNF(651)
        f.clauses.append([-var[1, 2, 3]])
        f.clauses += [[var[L] for L in {tuple(sorted((a, b, a ^ b))) for a in P for b in P if a != b}] for P in planes]
        for w, marks in enumerate(coloring, 1):    # lines of the plane over w which meet l in the point c+1
            for c in range(3):
                x, y = [var[tuple(sorted((c + 1, 4 * w + u, (4 * w + u) ^ (c + 1))))] for u in range(4) if u < u ^ (c + 1)]
                f.clauses += [[-x, -y], [x, y]] if c in marks else [[-x], [-y]]
                if w in (1, 2, 4, 8) and c == marks[0]:
                    f.clauses.append([x])          # by a map fixing l and the quotient pointwise
        low = {L: 2 if len({c for w in L for c in coloring[w - 1]}) == 3 else 4 for L in QLINES}
        spare = limit - sum(map(len, coloring)) - sum(low.values())
        assert spare >= 0
        over = []
        for L, K in skew.items():                  # at least low[L] of K are chosen, the total surplus is at most spare
            t = ITotalizer(lits=K, ubound=low[L] + spare, top_id=f.top)
            f.top = max(f.top, t.top_id)
            f.clauses += t.cnf.clauses + [[-t.rhs[low[L] + spare]]]
            over += t.rhs[low[L]:low[L] + spare]
        if over:
            f.count(over, "<=", spare)
        return f

    colorings = colorings2(show=False)
    for n, c in enumerate(colorings):
        report(f"q=2 coloring {n}, 121 lines", model(c, 121).solve(), False)
    m = model(colorings[0], 122).solve()
    report("q=2 control, 122 lines", m, True)
    chosen = {L for L in lines if var[L] in m}
    assert len(chosen) == 122 and all(any(set(L) <= P for L in chosen) for P in planes)
    print("the 122 lines meet the plane condition")


if __name__ == "__main__":
    {"colorings3": colorings3, "colorings2": colorings2, "lines2": lines2}[sys.argv[1]]()
