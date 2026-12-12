"""Exact finite consistency checks for the sparse perfection proof.

Run with Python 3.10 or later. The general statements are proved in the notes.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import ceil, comb, factorial, perm, prod


def subsets(points, k):
    return {frozenset(s) for s in combinations(points, k)}


def check_sampling(r):
    """Enumerate draws and independent samples with heavy and light vertices."""
    weights = (35, 24, 16, 15, 9, 2, 1)
    total = sum(weights)
    n = len(weights)
    t = 6
    scale = 8 * t
    host = range(n)
    missing = {s for s in subsets(host, r) if sum(s) % 3 == 1}
    collisions = absent = 0
    link_failures = [0] * n
    for draws in product(host, repeat=r):
        edge = frozenset(draws)
        weight = prod(weights[i] for i in draws)
        if len(edge) < r:
            collisions += weight
        elif edge in missing:
            absent += weight
        else:
            continue
        link_failures[draws[0]] += weight // weights[draws[0]]
    assert absent == factorial(r) * sum(prod(weights[i] for i in e) for e in missing)
    assert collisions + absent == sum(w * f for w, f in zip(weights, link_failures))
    b = comb(r, 2)
    s2 = Q(sum(w**2 for w in weights), total**2)
    s3 = Q(sum(w**3 for w in weights), total**3)
    error = 3 * comb(r, 3) * s3 + 3 * comb(r, 4) * s2**2
    assert b * s2 - error <= Q(collisions, total**r) <= b * s2

    p = [min(total, scale * w) for w in weights]
    heavy = {i for i in host if p[i] == total}
    assert 0 < len(heavy) < t
    for i in set(host) - heavy:
        count = sum(i in e and e - {i} <= heavy for e in missing)
        assert count * factorial(r - 1) * total ** (r - 1) <= (
            scale ** (r - 1) * link_failures[i]
        )

    mass = first = second = holes = 0
    for bits in product((0, 1), repeat=n):
        sample = {i for i in host if bits[i]}
        w = prod(p[i] if bits[i] else total - p[i] for i in host)
        mass += w
        first += w * len(sample)
        second += w * len(sample) ** 2
        holes += w * sum(e <= sample for e in missing)
    assert mass == total**n
    assert Q(first, mass) == Q(sum(p), total)
    assert Q(second, mass) - Q(first, mass) ** 2 == Q(
        sum(x * (total - x) for x in p), total**2
    )
    assert Q(holes, mass) == sum(
        Q(prod(p[i] for i in e), total**r) for e in missing
    )
    assert Q(holes, mass) <= Q(scale**r * absent, total**r * factorial(r))


def check_one_step(r):
    """Test both conditional-expectation estimates over partial maps."""
    n = r + 4
    vertices = set(range(n))
    missing = {s for s in subsets(vertices, r) if sum(s) % 4 in (0, 1)}
    pattern = {s for s in subsets(range(r + 2), r) if 0 in s or 2 in s}
    k_bound = 9
    density = {}
    for j in range(r + 1):
        for s in subsets(vertices, j):
            density[s] = Q(sum(s <= e for e in missing), comb(n - j, r - j))
    for s, prob in density.items():
        if len(s) < r:
            assert sum(density[s | {y}] for y in vertices - s) == (n - len(s)) * prob

    def q(images):
        return sum(
            (8 * k_bound) ** (r - 1 - j) * density[s]
            for j in range(r)
            for s in subsets(images, j)
        )

    def incident(f, v):
        total = 0
        for edge in pattern:
            if v in edge:
                s = frozenset(f[i] for i in edge if i in f)
                total += 8 ** (r - len(s)) * density[s]
        return total

    tested = 0
    for j in range(r + 1):
        for values in combinations(range(n), j):
            images = frozenset(values)
            if any(s <= images for s in missing):
                continue
            f = dict(enumerate(values))
            old_q = q(images)
            old_p = incident(f, j)
            new_p = delta = spoils = 0
            for y in vertices - images:
                extended = images | {y}
                new_p += incident({**f, j: y}, j)
                delta += q(extended) - old_q
                spoils += any(s <= extended for s in missing)
            assert 8 * new_p <= n * old_p
            assert 8 * k_bound * delta <= n * old_q
            assert spoils <= n * old_q
            tested += 1
    return tested


def check_switching():
    """All permutations of five images, including a dummy position."""
    forced = {0: 1, 1: 4}
    unused = set(range(5)) - set(forced.values())
    nonneighbors = [
        tuple(zip(domain, values))
        for k in (1, 2)
        for domain in combinations((2, 3), k)
        for values in permutations(unused, k)
    ]
    counts = Counter()
    for initial in permutations(range(5)):
        changed = list(initial)
        for i, y in forced.items():
            j = changed.index(y)
            changed[i], changed[j] = changed[j], changed[i]
        assert all(changed[i] == y for i, y in forced.items())
        counts[tuple(changed)] += 1
        for event in nonneighbors:
            if all(initial[i] == y for i, y in event):
                assert all(changed[i] == y for i, y in event)
    assert len(counts) == factorial(3) and set(counts.values()) == {perm(5, 2)}


def check_bounds(r):
    """Nontrivial large parameter examples and extension counts."""
    h = 10**30
    t = h ** (r - 1)
    d = t
    n = t + d
    rho = Q(1, n)
    m = t * h // 10**12
    eps = Q(1, 64 * r)
    k = ceil(8**r * m * rho / eps)
    assert m * rho >= 1 and m <= comb(t, r)
    assert r * k <= d and (r + 1) * k * 4 * r <= n
    assert (8 * k) ** (r - 1) * rho <= Q(1, 16)
    for j in range(1, r + 1):
        assert 2 * perm(n - (r + 1) * k, j) >= perm(n, j)
    q = t - 1
    b = comb(q - 1, r - 2)
    assert b == comb(q, r - 1) - comb(q - 1, r - 1)
    assert 2 * comb(q - 2, r - 3) < b
    assert Q(b, comb(q - 1, r - 1)) == Q(r - 1, q - r + 1)
    assert Q(r * m, t) * 5 ** (r - 1) * b / comb(q - 1, r - 1) < Q(1, 2)
    assert factorial(r) * t**2 <= q**r
    assert (r - 1) * h + 1 <= t
    assert 1 - Q(1, h ** (r - 1)) > Q(perm(q, r), q**r)


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization so assertions are enabled.")
    for r in (3, 4):
        check_sampling(r)
        print(f"r={r} verified sampling and {check_one_step(r)} partial injections")
    check_switching()
    print("verified switching on 120 permutations")
    for r in range(3, 7):
        check_bounds(r)
    print("verified example bounds for r=3 through 6")


if __name__ == "__main__":
    main()
