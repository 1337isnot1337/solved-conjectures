"""Check the mean bounds with labelled placements and root-free cuts."""

from functools import cache
from itertools import product
from math import comb, factorial
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

original = run_path(str(Path(__file__).resolve().with_name("team30.py")))
F = factorial(9)**3
tops = range(3)
Q = 80
W = sum(comb(3, i) * comb(3, j) * comb(3, k) *
        factorial(2*i+k) * factorial(9-2*i-k) *
        factorial(2*j+i) * factorial(9-2*j-i) *
        factorial(2*k+j) * factorial(9-2*k-j)
        << (Q*(999 - (2*i+k) - 10*(2*j+i) - 100*(2*k+j)))
        for i, j, k in product(range(4), repeat=3))
power = tuple(10**j for j in tops)
coeffmask = (1 << Q)-1


@cache
def evaluate(v):
    # Each coefficient counts a subset of matching edges.
    value = W
    for e in v:
        value += value << (Q*e)
    return value


@cache
def direct_fee(inner, outer, unmarked):
    value = evaluate(unmarked)
    total = 0
    # In each complementary pair take just the side missing the root.
    for seed in range(4):
        if any(bool(a & seed) != bool(b & seed) for a, b in inner):
            continue
        pos = 999 - sum(c for a, c in outer if seed & a)
        total += (value >> (Q*pos)) & coeffmask
    return (total-F)*1000000


def matching(d):
    r, s, t = d
    # The number crossing from i to j is half the sum of their
    # available degrees minus that of the third team.
    R = [10-2*r, 11-2*s, 11-2*t]
    team = [3, 0]
    for j in tops:
        team.extend([j, j]*d[j])
        k = (j+1) % 3
        h = (j+2) % 3
        m = (R[j] + R[k] - R[h])//2
        if m < 0:
            return None
        team.extend([j, k]*m)
    assert len(team) == 34 and all(team.count(j) == 11 for j in tops)
    return tuple(team)


def initial(team, style):
    # The root is 0. Every matched pair is numbered 2h and 2h+1.
    if style < 2:
        slots = (range(2, 34) if style == 0 else (1,))
        for u in slots:
            if team[u] != 0:
                continue
            for v, w in product(range(2, 34), repeat=2):
                if (team[v], team[w]) != (1, 2) or len({u//2, v//2, w//2}) != 3:
                    continue
                marks = (u, v, w)
                key = tuple(team[p ^ 1] for p in marks if p != 1)
                yield key, marks
    else:
        for v in range(2, 34):
            if team[v] == 1 and team[v ^ 1] == 2:
                yield style-2, (1, v, v ^ 1)
                break


def compute(team, fixed, style):
    A, B, C = ([p for p, j in enumerate(team) if j == i and p not in fixed] for i in tops)
    assert (len(A), len(B), len(C)) == (10, 10, 10)
    costs = []
    first = ((1, 1, 1), (1, 1, 1), (1, 2, 2), (1, 1, 2), (1, 2, 1))[style]
    val = [0]*34
    val[0] = 4
    for j, p in enumerate(fixed):
        val[p] = first[j]
    for xyz in product(A, B, C):
        for j, v in enumerate(xyz):
            val[v] = 3-first[j]
        inner, outer, unmarked = [], [], []
        fee = 0
        for x in range(0, 34, 2):
            y = x+1
            a, b = val[x], val[y]
            i, j = team[x], team[y]
            if a and b:
                if x == 0:
                    fee -= 12132
                elif i == j:
                    fee -= 4951
                elif a == b:
                    fee += 21252
                else:
                    fee -= 4117
                inner.append((min(a, b), max(a, b)))
            elif a or b:
                outer.append((a or b, power[j if a else i]))
            else:
                unmarked.append(power[i]+power[j])
        for v in xyz:
            val[v] = 0
        # The three nonempty choices consisting of whole seeds, with
        # the root on the selected side precisely for one seed.
        if any(not any(a & mask for a, j in outer)
               and all(bool(a & mask) == bool(b & mask) for a, b in inner)
               for mask in (3, 5, 6)):
            continue
        z = direct_fee(tuple(sorted(inner)), tuple(sorted(outer)), tuple(sorted(unmarked)))
        costs.append(z-fee*F)
    g = 669 if style < 2 else 670
    assert len(costs) >= g
    costs.sort(reverse=True)
    return (sum(costs[:g]) + g*F - 1)//(g*F)


def main():
    amounts = [0]*5
    for d in product(range(6), repeat=3):
        team = matching(d)
        if team is None:
            continue
        for style in range(5):
            models = dict(initial(team, style))
            result = {k: compute(team, p, style) for k, p in models.items()}
            if style < 2:
                expect = dict(original["fixed_first"](d, bool(style)))
            else:
                alt = original["split"](d)
                expect = {} if alt is None else {style-2: alt[style-2]}
            assert expect == result, (d, style, expect, result)
            amounts[style] += len(models)
    print("Labelled computations agree", amounts, sum(amounts))
    assert sum(amounts) == 3119


if __name__ == "__main__":
    main()
