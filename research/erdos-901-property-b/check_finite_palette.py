"""Exact checks for the size errors and conditioning in FINITE-PALETTE.md."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def restrictions():
    # Check (8) separately for every value of R. Both signs have the same law.
    points = 0
    instances = 0
    for size in range(3, 26):
        for n in range(2, (size + 1) // 2 + 1):
            for u in range(size % 2, size + 1, 2):
                fixed = (size - u) // 2
                denom = comb((size + 1) // 2, n)
                transformed = [Q(0) for _ in range(n + 1)]
                for marked in range(u + 1):
                    total = fixed + marked
                    if total < n:
                        continue
                    weight = Q(comb(u, marked) * comb(total, n), 2**u * denom)
                    row = [
                        Q(comb(marked, r) * comb(fixed, n - r), comb(total, n))
                        for r in range(n + 1)
                    ]
                    assert sum(row) == 1
                    assert sum(r * p for r, p in enumerate(row)) == Q(n * marked, total)
                    for r, p in enumerate(row):
                        transformed[r] += weight * p
                for r in range(n + 1):
                    direct = Q(comb(u, r) * comb(fixed, n - r), 2**r * denom)
                    assert direct == transformed[r]
                    points += 1
                instances += 1
    return instances, points


def gamma_check(rows, ground):
    sizes = [len(e) for e in rows]
    s = min(sizes)
    delta = max(sizes) - s
    subsets = [
        frozenset(z)
        for r in range(len(ground) + 1)
        for z in combinations(ground, r)
    ]

    def phi(u):
        return Q(u * u, s + u)

    u = {}
    gamma = {}
    correction = {}
    for a in subsets:
        early = [e for e in rows if e <= a]
        num = u[a] = len(early)
        deg = [sum(x in e for e in early) for x in ground]
        gamma[a] = sum(
            Q(s * d * (num - d), (s + num) * (s + num - d)) for d in deg
        )
        correction[a] = (Q(sum(deg), num) - s) * phi(num) if num else Q(0)
        loss = sum(phi(num) - phi(num - d) for d in deg)
        assert loss - s * phi(num) == gamma[a] + correction[a]
        assert correction[a] >= 0

    nested = 0
    for a, larger in product(subsets, repeat=2):
        if a <= larger:
            assert gamma[a] <= 2 * gamma[larger] + delta * u[larger]
            nested += 1

    # Differentiate the probability of each exact early set.
    for y in (Q(1, 5), Q(2, 5), Q(1, 2), Q(4, 5)):
        left = right = Q(0)
        for a in subsets:
            i, j = len(a), len(ground) - len(a)
            probability = y**i * (1 - y) ** j
            left += probability * (i - j * y / (1 - y) - s) * phi(u[a])
            right += probability * (gamma[a] + correction[a])
        assert left == right
    return nested


def cap_checks():
    # Include ties of row size and repetitions of an indexed row.
    ground = tuple(range(5))
    candidates = [frozenset(z) for r in (3, 4) for z in combinations(ground, r)]
    families = [
        candidates,
        candidates[::2] + [candidates[-1]] * 17,
        [candidates[0]] * 8 + candidates[-5:],
        candidates[1:6] + candidates[8:],
    ]
    return sum(gamma_check(rows, ground) for rows in families)


if __name__ == "__main__":
    print("Restrictions and separate residual-size identities:", restrictions())
    print("Nested early-set checks:", cap_checks())
