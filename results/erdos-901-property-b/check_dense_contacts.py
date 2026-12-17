"""Small exact checks for DENSE-CONTACTS.md, independent of asymptotic constants."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, comb, factorial


def require(condition):
    if not condition:
        raise ArithmeticError("contact inequality failed")


def subsets(items, size):
    return tuple(map(frozenset, combinations(items, size)))


def powerset(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def disjoint_matching(sets, size):
    return any(
        sum(map(len, candidate)) == len(frozenset().union(*candidate))
        for candidate in combinations(sets, size)
    )


def saturation():
    """Exhaust all uniform contact families on five points at three cap scales."""
    points = frozenset(range(5))
    families = 0
    hits = Counter()
    for a in (1, 2, 3):
        sets = subsets(points, a)
        parts = {A: [b for r in range(1, a + 1) for b in subsets(A, r)] for A in sets}
        for u in (F(1), F(3, 2), F(2)):
            caps = {r: ceil(u ** (a - r)) for r in range(1, a + 1)}
            for heavy in powerset(sets):
                degree = Counter()
                chosen = []
                for A in heavy:
                    if all(degree[b] < caps[len(b)] for b in parts[A]):
                        chosen.append(A)
                        degree.update(parts[A])
                tight = {b for b, count in degree.items() if count == caps[len(b)]}
                require(all(any(b <= A for b in tight) for A in heavy))
                require(all(v <= caps[len(b)] for b, v in degree.items()))
                for r in range(1, a + 1):
                    n_tight = sum(len(b) == r for b in tight)
                    require(n_tight * u ** (a - r) <= comb(a, r) * len(chosen))
                    hits[a, r] += n_tight
                families += 1
    require(all(hits[a, r] for a in range(1, 4) for r in range(1, a + 1)))
    return families


def marking():
    """Check the matching tail and the cover from maximal matchings."""
    points = frozenset(range(6))
    cases = 0
    for r in (1, 2, 3):
        sets = subsets(points, r)
        for family in (sets, sets[::2], sets[1::3], tuple(A for A in sets if 0 in A)):
            masses = Counter()
            for free in powerset(points):
                available = [A for A in family if A.issubset(free)]
                marks = set()
                for A in available:
                    if A.isdisjoint(marks):
                        marks.update(A)
                require(all(not A.isdisjoint(marks) for A in available))
                for t in (1, 2, 3):
                    if disjoint_matching(available, t):
                        masses[t] += F(2 ** (6 - len(free)), 3**6)
                    else:
                        require(len(marks) <= (t - 1) * r)
            for t in (1, 2, 3):
                require(masses[t] <= F(len(family) ** t, factorial(t) * 3 ** (r * t)))
                cases += 1
    return cases


def drawing():
    """Enumerate the conditional law of one weighted draw per heavy contact."""
    # Three contacts, each with two possible neighbors. Outside sets may overlap.
    edges = ((0, 1), (0, 2), (0, 1), (1, 3), (0, 3), (2, 3))
    threshold = F(1, 2)
    inclusion = Counter()
    q = F(0)
    # -1 assigned to opposite, 0 free, 1 assigned against opposite, equally likely.
    for state in product((-1, 0, 1), repeat=4):
        weight = [F(1), F(1, 2), F(0)]
        z = [weight[state[x] + 1] * weight[state[y] + 1] for x, y in edges]
        heavy = []
        for j in (0, 2, 4):
            total = z[j] + z[j + 1]
            if total >= threshold:
                heavy.append([(h, z[h] / total) for h in (j, j + 1)])
        if len(heavy) < 2:
            continue
        q += F(1, 81)
        for selection in product(*heavy):
            mass = F(1, 81)
            for _, prob in selection:
                mass *= prob
            for chosen in powerset(tuple(j for j, _ in selection)):
                inclusion[chosen] += mass
    require(0 < q < 1 and inclusion[()] == q)
    for chosen in powerset(tuple(range(len(edges)))):
        outside = set().union(*(edges[j] for j in chosen))
        bound = F(1, 2 ** len(outside)) / (q * threshold ** len(chosen))
        require(inclusion[chosen] / q <= bound)
        if len({j // 2 for j in chosen}) < len(chosen):
            require(not inclusion[chosen])
    return q


if __name__ == "__main__":
    print(f"{saturation()} capped families, {marking()} matching bounds")
    print(f"conditional drawing checks passed with outside probability {drawing()}")
