#!/usr/bin/env python3
"""Verify an incompatible set of cuts on two offsets of Samar's n=500 leaf."""

import argparse
import hashlib
import json
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path


DIGEST = "b76420db6fd15f0bc1438e33031f2783c8d3205499fb5f9971841c44caa0c30c"
# Zero-based row indices in the pinned leaf, listed separately for the two offsets.
PAIRS = {
    "boundary_rlt_cuts": ([0], [0, 3]),
    "tri_cuts": ([1806, 2494, 2961, 3314], [1743, 1806, 2494]),
    "wb_k5_cuts": ([], [284]),
    "wb_tri_cuts": ([3336, 4916, 5414, 5424, 7060, 7351, 7850],
                    [1410, 1967, 3336, 3339, 4916, 5414, 6698, 6711,
                     7061, 7086, 7087]),
}
# Interior signs alternate starting at minus. Both normalized endpoint signs are minus.
RUNS = (65, 18, 8, 11, 20, 20, 14, 17, 7, 8, 7, 22, 5,
        64, 8, 19, 8, 15, 8, 15, 17, 20, 16, 21, 66)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def signed(terms, sign):
    return [sign*x for x in terms]


def cut_variables(family, row, bins, n):
    if family == "boundary_rlt_cuts":
        i, j, sign, _ = row
        return [bins[i], signed(bins[j], sign)], 2
    if family == "tri_cuts":
        i, j, k, ij, jk, ik, _ = row
        require(ij*jk*ik == 1, "triangle sign error")
        return [bins[i], signed(bins[j], ij), signed(bins[k], ik)], 3
    if family == "wb_tri_cuts":
        sb, i, j, bi, bj, ij, _ = row
        require(bi*bj*ij == 1, "wrapped triangle sign error")
        return [bins[0] + signed(bins[n], sb), signed(bins[i], bi), signed(bins[j], bj)], 3
    # Other hypermetric rows consist of their indices, signs, and weight.
    size = (len(row)-1)//2
    indices, signs = row[:size], row[size:2*size]
    if family.startswith("wb_"):
        variables = [bins[0] + signed(bins[n], indices[0]), *(bins[j] for j in indices[1:])]
    else:
        variables = [bins[j] for j in indices]
    return [signed(v, s) for v, s in zip(variables, signs)], size//2+2


def corner_clauses(family, row, bins, n):
    variables, need = cut_variables(family, row, bins, n)
    for subset in combinations(variables, need):
        for picks in product(*subset):
            yield tuple(sorted(picks))
            yield tuple(sorted(-v for v in picks))


def feasible(clauses):
    # Branch on both signs after propagating all one-literal clauses.
    while True:
        units = {c[0] for c in clauses if len(c) == 1}
        if () in clauses or any(-v in units for v in units):
            return False, 1
        if not units:
            break
        clauses = [tuple(v for v in c if -v not in units) for c in clauses
                   if not any(v in units for v in c)]
    if not clauses:
        return True, 1
    width = min(map(len, clauses))
    frequency = Counter(abs(v) for c in clauses if len(c) == width for v in c)
    variable = frequency.most_common(1)[0][0]
    ok, left = feasible(clauses + [(variable,)])
    if ok:
        return True, left+1
    ok, right = feasible(clauses + [(-variable,)])
    return ok, left+right+1


def single_cut(leaf, n):
    spins = [-1, *[(-1 if j % 2 == 0 else 1) for j, length in enumerate(RUNS)
                   for _ in range(length)], -1]
    require(len(spins) == n+1 and sum(spins[1:-1])+spins[0] == 0, "unbalanced witness")
    bins = [[i+1] for i in range(n+1)]
    def spin(v):
        return spins[abs(v)-1] * (1 if v > 0 else -1)
    total = 0
    for family in ("tri_cuts", "wb_tri_cuts", "k5_cuts", "wb_k5_cuts", "k7_cuts",
                   "wb_k7_cuts", "k9_cuts", "boundary_rlt_cuts"):
        for row in leaf[family]:
            require(all(any(spin(v) > 0 for v in c) for c in corner_clauses(family, row, bins, n)),
                    f"one-cut witness failed {family}")
            total += 1
    for typ, i, sa, sb, _ in leaf["delta_bnd_cuts"]:
        a = spins[n if typ == 2 else 0]
        b = spins[n if typ == 3 else i]
        require((1+sa*a)*(1+sb*b) == 0, "one-cut delta-boundary witness failed")
        total += 1
    return total


def verify(path):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == DIGEST, "wrong source bytes")
    leaf = json.loads(raw)["leaves"][0]
    n = leaf["n"]
    require(n == 500, "wrong mesh")
    print("A balanced one-cut assignment saturates all", single_cut(leaf, n), "listed cuts.")
    clauses = set()
    weights = []
    phase_clauses = [set(), set()]
    for family, by_phase in PAIRS.items():
        for phase, indices in enumerate(by_phase):
            # Fine cell k, counted from zero, uses Boolean literal k+1.
            bins = [[k+1 for k in (2*i-phase, 2*i+1-phase) if 0 <= k <= 2*n]
                    for i in range(n+1)]
            for index in indices:
                row = leaf[family][index]
                weights.append(F(row[-1]))
                phase_clauses[phase].update(corner_clauses(family, row, bins, n))
    for group in phase_clauses:
        require(feasible(sorted(group))[0], "an individual phase must be feasible")
        clauses.update(group)
    ok, nodes = feasible(sorted(clauses))
    require(len(weights) == 29 and len(clauses) == 762 and not ok, "paired proof failed")
    require(min(weights) > F(6, 10**13), "insufficient cut weight")
    print("The 29 selected phase/row pairs give", len(clauses), "clauses on",
          len({abs(v) for c in clauses for v in c}), "fine cells.")
    print("Both phases individually pass. Together they are inconsistent in", nodes, "search nodes.")
    print("Integrated weighted slack exceeds", F(6, 48*10**13))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    verify(parser.parse_args().certificate)
