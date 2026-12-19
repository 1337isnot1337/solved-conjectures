"""Exact small-denominator obstruction for the connected shell.

Each list in a triple represents one fiber. All bounds enlarge the feasible
set. The program never searches over presumed examples of a 99-graph.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import gcd, isqrt


def profiles(t):
    # At least one 0 per fiber. The squared range is <= 2 times the variance sum.
    cap = isqrt(11*t*t//6)
    target = 11*t*t
    groups = {}
    for tail in combinations_with_replacement(range(cap+1), 11):
        row = (0,) + tail
        cost = 12*sum(x*x for x in row) - sum(row)**2
        if cost <= target:
            groups.setdefault(cost, []).append(row)
    for a, b in product(sorted(groups), repeat=2):
        c = target-a-b
        if not a <= b <= c or c not in groups:
            continue
        for r, s, u in product(groups[a], groups[b], groups[c]):
            if (a == b and r > s) or (b == c and s > u):
                continue
            if gcd(t, *(r+s+u)) == 1 and (sum(r+s+u)-t) % 6 == 0:
                yield r, s, u


def coverage(t, rows):
    # Subtract a modal residue per fiber, breaking ties by the smaller residue.
    mode = [max(range(t), key=lambda b: sum(x % t == b for x in r))
            for r in rows]
    value = ((sum(map(sum, rows))-t)//6 - 2*sum(mode)) % t
    marked = [(i, (x-mode[i]) % t) for i, row in enumerate(rows)
              for x in row if x % t != mode[i]]
    if value and len(marked) <= 6:
        return False
    for pos, (i, a) in enumerate(marked):
        if a == value:
            continue
        # Every one of the ten rows through pos must pay at least two.
        budget = 0
        for other, (j, b) in enumerate(marked):
            if pos != other:
                budget += (1 if i == j else 2) * (2 if (a+b) % t == value else 1)
        if budget < 20:
            return False
    return True


def moments(t, rows, lam):
    # Possible pairs (sum of squares of neighbor sums, mixed product)
    # within each fiber. Permit every permutation of equal-weight vertices.
    total = sum(map(sum, rows))
    high = sum(r[-1] for r in rows)
    possible = {(0, 0)}
    for row in rows:
        per_fiber = set()
        for offset in range(t):
            groups = []
            for x, count in Counter(row).items():
                values = range((lam*x+offset) % t, high+1, t)
                groups.append({(sum(v), sum(y*y for y in v), x*sum(v))
                               for v in combinations_with_replacement(values, count)})
            for g in product(*groups):
                if sum(a for a, _, _ in g) == total:
                    per_fiber.add((sum(b for _, b, _ in g), sum(c for _, _, c in g)))
        possible = {(a+c, b+d) for a, b in possible for c, d in per_fiber}
    return any(4*q == total**2+11*t*t and 12*p == total**2-t*t
               for q, p in possible)


def check(t):
    raw = covered = left = 0
    for rows in profiles(t):
        raw += 1
        if not coverage(t, rows):
            continue
        covered += 1
        if any(moments(t, rows, lam) for lam in (3, -4)):
            left += 1
    print(t, raw, covered, left)
    if not raw or left:
        raise ValueError("inconclusive denominator test")


if __name__ == "__main__":
    print("t primitive covered surviving")
    check(2)
    check(3)
