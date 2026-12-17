"""Exact finite checks accompanying SPREAD.md."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def require(condition):
    if not condition:
        raise ArithmeticError("spread check failed")


def balanced_laws():
    cases = 0
    for m in range(4, 98, 2):
        for s in range(m // 4 + 1):
            # Count balanced extensions of a specified word of length s.
            probabilities = [
                F(comb(m - s, m // 2 - j), comb(m, m // 2)) for j in range(s + 1)
            ]
            ratio = prod(F(m - 2*i, m - 2*i - 1) for i in range(s // 2))
            require(max(probabilities) * 2**s == ratio < 2)
            mono = prod(1 - F(i, m - i) for i in range(s))
            require(probabilities[0] * 2**s == mono)
            cases += len(probabilities)
    return cases


def moments():
    # W has twelve balanced points. Only the first three occur in the constraints.
    # The center uses one. The exterior union uses up to two others.
    # Off W use p = 1/3 with the two signed outcomes equally likely.
    center = (0, 12, 13)
    possible = ((1, 14), (1, 15), (2, 14), (14, 15))
    tests = 0
    for length in range(1, 5):
        for parts in combinations(possible, length):
            exterior = set().union(*parts)
            total = F(0)
            independent = F(0)
            for inside in product((-1, 1), repeat=3):
                if inside[0] == -1:
                    continue
                prob = F(comb(9, 6 - inside.count(1)), comb(12, 6))
                for outside in product((-1, 0, 1), repeat=4):
                    signs = dict(enumerate(inside))
                    signs.update(enumerate(outside, start=12))
                    if any(signs[v] == -1 for v in center):
                        continue
                    weight = {-1: F(1), 0: F(1, 2), 1: F(0)}
                    z = prod(weight[signs[v]] for part in parts for v in part)
                    total += prob * z / 81
                    independent += F(1, 8) * z / 81
            require(total <= 2 * independent)
            require(2 * independent <= F(2, 2**(len(center) + len(exterior))) * F(4, 3)**2)
            tests += 1
    return tests


def cutoff():
    # One row per center, with a two-point contact. Enumerate all possible
    # load profiles up to coordinate permutation, adding a whole batch at once.
    tests = 0
    for threshold in (1, 2):
        layers = {(0,) * 6}
        for step in range(3):
            next_layers = set()
            for loads in layers:
                usable = [i for i, x in enumerate(loads) if x < threshold]
                require(6 - len(usable) <= 4 * step)
                rows = list(combinations(usable, 2))
                if not rows:
                    continue
                # Enumerate increments for the batch.
                states = {loads}
                for size in range(1, 2 * threshold + 1):
                    new_states = set()
                    for previous in states:
                        for row in rows:
                            inc = Counter(row)
                            new_states.add(tuple(x + inc[i] for i, x in enumerate(previous)))
                    states = new_states
                    if size >= threshold:
                        for result in states:
                            require(max(result) < 3 * threshold)
                            next_layers.add(tuple(sorted(result)))
                            tests += 1
            layers = next_layers
    return tests


if __name__ == "__main__":
    print(f"{balanced_laws()} sign counts and {moments()} joint moments")
    print(f"{cutoff()} batch transitions")
