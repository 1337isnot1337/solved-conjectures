#!/usr/bin/env python3
"""Check the sharp gap 240 for Sprague-Grundy value 3 in i-Mark with moves -1, /2, /3.

The game: from n > 0 a player may move to n - 1, to n/2 if n is even and to
n/3 if 3 divides n. Position 0 has no moves. G is the Sprague-Grundy function.
Every position has at most three options, so G(n) is in {0, 1, 2, 3}.

Claims checked:

1. Direct prefix: every n < 3888 has some m with n < m <= n + 240 and G(m) = 3.
2. Local certificates: for every k >= 0 and every r in [3888, 5184), some
   candidate offset j of the window containing r has G(1296k + j) = 3, with
   r < j <= r + 240. Each window is a finite set of affine positions s*k + j
   with 6 | s and j > 0. At such a position the three game rules give
   G(sk + j) = mex(G(sk + j - 1), G((s/2)k + j/2) if 2 | j, G((s/3)k + j/3) if 3 | j),
   an identity that holds for every k >= 0. Positions not listed as equations
   are left completely free. An exhaustive search shows that no assignment of
   values in {0, 1, 2, 3} satisfies all listed equations while every candidate
   avoids 3. The windows are the contributor's certificate data; this script
   re-encodes them from the game rules and decides each instance with the
   CaDiCaL solver from python-sat (pip install python-sat). As sanity checks
   it confirms that each window's equations are satisfiable on their own and
   that the actual values at k = 0, 1, 2 satisfy every listed equation.
3. Sharpness (unless --skip-sharp): G(147707580) = G(147707820) = 3 and no
   position strictly between them has value 3. This is a direct computation of
   the first 147,707,821 values (about 150 MB of memory).

Usage: python3 check_imark_gap.py [--skip-sharp]
"""

import argparse
import hashlib
import json
import sys
import time
from pathlib import Path

M = 1296
START = 3888
GAP = 240
WINDOWS = Path(__file__).resolve().with_name("imark_windows.json")
WINDOWS_SHA256 = "f9d0a5dc69d0a8ec5ae763d40a1f223658eea2972f3b9a8705d1694e05183159"
SHARP = (147707580, 147707820)


def mex(values):
    v = 0
    while v in values:
        v += 1
    return v


def grundy_prefix(limit):
    """G(0..limit) by the literal game rules."""
    g = [0] * (limit + 1)
    for n in range(1, limit + 1):
        opts = {g[n - 1]}
        if n % 2 == 0:
            opts.add(g[n // 2])
        if n % 3 == 0:
            opts.add(g[n // 3])
        g[n] = mex(opts)
    return g


def options(node):
    s, j = node
    assert s % 6 == 0 and j > 0, node
    out = [(s, j - 1)]
    if j % 2 == 0:
        out.append((s // 2, j // 2))
    if j % 3 == 0:
        out.append((s // 3, j // 3))
    return out


def clauses(equations, goals):
    """CNF for: each value is one of 0..3, every listed equation is a mex, optional goals avoid 3."""
    points = sorted(set(equations) | set(goals) | {p for e in equations for p in options(e)})
    var = {p: [4 * i + 1 + v for v in range(4)] for i, p in enumerate(points)}
    cnf = []
    for lits in var.values():
        cnf.append(list(lits))
        cnf.extend([-a, -b] for i, a in enumerate(lits) for b in lits[i + 1:])
    for e in equations:
        children = [var[p] for p in options(e)]
        for v, z in enumerate(var[e]):
            # z = v implies no option has value v ...
            cnf.extend([-z, -c[v]] for c in children)
            # ... and every value below v occurs among the options.
            cnf.extend([-z] + [c[u] for c in children] for u in range(v))
    goal_clauses = [[-var[g][3]] for g in goals]
    return cnf, goal_clauses, len(points)


def solve(cnf):
    from pysat.solvers import Solver
    with Solver(name="cadical153", bootstrap_with=cnf) as solver:
        return solver.solve()


def check_consistency(equations, g):
    """The equations must hold for the actual values at k = 0, 1, 2."""
    for k in range(3):
        for e in equations:
            s, j = e
            z = g[s * k + j]
            assert z == mex({g[t * k + i] for t, i in options(e)}), (e, k)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--skip-sharp", action="store_true",
                        help="skip the 147,707,821-position direct computation")
    args = parser.parse_args()

    raw = WINDOWS.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    assert digest == WINDOWS_SHA256, f"unexpected certificate digest {digest}"
    windows = json.loads(raw)

    limit = 2 * M + 5292 + GAP
    g = grundy_prefix(limit)

    # 1. Prefix.
    threes = [m for m in range(limit + 1) if g[m] == 3]
    for n in range(START):
        assert any(n < m <= n + GAP for m in threes), n
    print(f"prefix: every n < {START} has a value-3 position within {GAP} (first is {threes[0]})")

    # 2. Windows.
    covered = START
    total_equations = total_goals = 0
    for i, (lo, raw_eq, raw_goals) in enumerate(windows):
        equations = [tuple(e) for e in raw_eq]
        goals = [tuple(x) for x in raw_goals]
        hi = windows[i + 1][0] if i + 1 < len(windows) else min(j for _, j in goals)
        assert lo == covered and lo < hi, (lo, hi, covered)
        for s, j in goals:
            # Candidate must lie strictly after every r in [lo, hi) and within GAP of every such r.
            assert s == M and hi <= j <= lo + GAP, (lo, hi, j)
        assert len(set(equations)) == len(equations)
        for e in equations:
            options(e)  # asserts 6 | s and j > 0
        check_consistency(equations, g)
        cnf, goal_clauses, nvars = clauses(equations, goals)
        assert solve(cnf), f"window starting at {lo}: equations alone are inconsistent"
        assert not solve(cnf + goal_clauses), f"window starting at {lo} is satisfiable"
        print(f"window [{lo},{hi}): {len(equations)} equations, {nvars} values, "
              f"{len(goals)} candidates; consistent alone, unsatisfiable with every candidate != 3")
        covered = hi
        total_equations += len(equations)
        total_goals += len(goals)
    assert covered >= START + M, covered
    print(f"windows: {len(windows)} windows, {total_equations} equations, {total_goals} candidates "
          f"cover every r in [{START},{START + M})")

    # Cross-check the combined bound directly on the computed range.
    for n in range(limit - GAP):
        assert any(g[m] == 3 for m in range(n + 1, n + GAP + 1)), n

    # 3. Sharpness.
    if args.skip_sharp:
        print("sharpness: skipped")
        return
    a, b = SHARP
    t0 = time.time()
    h = bytearray(b + 1)
    for n in range(1, b + 1):
        x = h[n - 1]
        y = h[n >> 1] if not n & 1 else 4
        zz = h[n // 3] if n % 3 == 0 else 4
        v = 0
        while v == x or v == y or v == zz:
            v += 1
        h[n] = v
    assert h[a] == 3 and h[b] == 3, (h[a], h[b])
    assert all(h[n] != 3 for n in range(a + 1, b)), "a value 3 between the witnesses"
    assert all(h[n] == g[n] for n in range(limit + 1))
    print(f"sharpness: G({a}) = G({b}) = 3 with no value 3 strictly between "
          f"({time.time() - t0:.0f} s)")


if __name__ == "__main__":
    sys.exit(main())
