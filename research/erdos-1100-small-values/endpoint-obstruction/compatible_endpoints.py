"""Certify optimal simultaneous equal-sum endpoint choices for a fixed block."""

import argparse
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

import numpy as np
from scipy.optimize import linprog

from block_repetition import block_fibers, fiber_statistics
from optimize_block import positive_secondary


def difference(n, high, low):
    return tuple(((high >> i) & 1) - ((low >> i) & 1) for i in range(n))


def endpoint_choices(primary):
    n = len(primary)
    groups = []
    for fiber in block_fibers(primary):
        options = []
        for a, b in combinations(fiber, 2):
            if a & b:
                continue
            for low, high in ((a, b), (b, a)):
                options.append(frozenset(
                    [difference(n, x, low) for x in fiber if x != low]
                    + [difference(n, high, x) for x in fiber if x != high]
                ))
        if options:
            groups.append(tuple(options))
    return groups


class StrictFeasibility:
    """Use a numerical LP only to propose a certificate; check it exactly."""

    def __init__(self, n):
        self.n = n
        self.feasible = 0
        self.infeasible = 0
        self.solve = lru_cache(maxsize=20000)(self._solve)

    def _solve(self, rows):
        if not rows:
            return (0,) * self.n
        array = np.array(rows, dtype=float)
        result = linprog(np.zeros(self.n), A_ub=-array, b_ub=-np.ones(len(rows)),
                         bounds=[(None, None)] * self.n, method="highs")
        if result.success:
            margin = min(array @ result.x)
            if margin > 0:
                scale = max(1, (self.n + 1) / margin)
                integral = tuple(round(value * scale) for value in result.x)
                if all(sum(x * y for x, y in zip(row, integral)) > 0 for row in rows):
                    self.feasible += 1
                    return integral
        else:
            dual = linprog(np.zeros(len(rows)), A_eq=np.vstack([array.T, np.ones(len(rows))]),
                           b_eq=np.array([0] * self.n + [1]), bounds=(0, None),
                           method="highs")
            if dual.success:
                support = [i for i, x in enumerate(dual.x) if x > 1e-9]
                for limit in (100, 10000, 1000000):
                    coeffs = [Fraction(float(dual.x[i])).limit_denominator(limit) for i in support]
                    if (coeffs and all(c > 0 for c in coeffs) and
                        all(sum(c * rows[i][j] for i, c in zip(support, coeffs)) == 0
                            for j in range(self.n))):
                        self.infeasible += 1
                        return None
        raise ArithmeticError("LP supplied neither an exact positive vector nor a dependence")


class NodeLimit(Exception):
    pass


def optimize(primary, seed_secondary, node_limit):
    n = len(primary)
    groups = endpoint_choices(primary)
    lp = StrictFeasibility(n)
    fibers = block_fibers(primary)
    best = fiber_statistics(fibers, seed_secondary)[2]
    witness = tuple(seed_secondary)
    visited = 0

    def visit(rows, pending, achieved):
        nonlocal best, witness, visited
        if achieved + len(pending) + 1 <= best:
            return
        if visited >= node_limit:
            raise NodeLimit
        visited += 1
        surviving = []
        for group in pending:
            options = []
            for option in group:
                merged = rows | option
                signs = lp.solve(tuple(sorted(merged)))
                if signs is not None:
                    candidate = generic_secondary(primary, signs)
                    score = fiber_statistics(fibers, candidate)[2]
                    if score > best:
                        best, witness = score, candidate
                    options.append((merged, option))
            if options:
                surviving.append(options)
        if achieved + len(surviving) + 1 <= best:
            return
        smallest = min(range(len(surviving)), key=lambda i: len(surviving[i]))
        chosen = surviving.pop(smallest)
        others = tuple(tuple(option for _, option in group) for group in surviving)
        for merged, _ in chosen:
            visit(merged, others, achieved + 1)
        visit(rows, others, achieved)

    complete = True
    try:
        # Reversing the secondary direction preserves the score and reverses
        # endpoints in every group. No orientations are omitted in this search.
        visit(frozenset(), tuple(groups), 0)
    except NodeLimit:
        complete = False
    assert fiber_statistics(fibers, witness)[2] == best
    return best, witness, complete, visited, lp.feasible, lp.infeasible, len(groups) + 1


def generic_secondary(primary, signs):
    radix = 1 << len(signs)
    return tuple(positive_secondary(primary, [radix * v + (1 << i) for i, v in enumerate(signs)]))


EXAMPLES = {
    5: ((6, 4, 3, 2, 5), (25, 24, 28, 2, 64)),
    6: ((1, 2, 3, 4, 5, 7), (4, 2, 2, 1, 10, 2)),
    7: ((10, 4, 7, 16, 5, 8, 14), (4225, 512, 12, 1706, 1184, 2560, 6272)),
    8: ((10, 20, 7, 16, 5, 8, 14, 24),
        (67600, 60050, 192, 27296, 18944, 140664, 100352, 192553)),
}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, choices=EXAMPLES, default=8)
    parser.add_argument("--node-limit", type=int, default=1000)
    args = parser.parse_args()
    if args.node_limit < 1:
        parser.error("node limit must be positive")
    primary, seed = EXAMPLES[args.size]
    best, witness, complete, nodes, yes, no, upper = optimize(primary, seed, args.node_limit)
    print(f"size={args.size} D={best} H+1={upper} complete={complete} "
          f"nodes={nodes} certified_feasible={yes} certified_infeasible={no}")
    print(f"primary={primary}\nsecondary={witness}")
