"""Explicit polynomial blocks, link supports and tagged-code comparisons."""

from collections import Counter
from itertools import combinations, product
from math import comb, factorial


def descendants(d, i):
    count = 0
    for degree in reversed(d[i - 1:]):
        count = degree * (1 + count)
    return count


def tagged_ceiling(n, d):
    r = len(d) + 1
    bounds = []
    for j in range(1, r):
        limit = min(n // r, (descendants(d, j) - 1) // (r - j))
        # At fixed tag count t the largest feasible alphabet maximizes p**j.
        sizes = ((n // (r * t))**j * t**r for t in range(1, limit + 1))
        bounds.append(max(sizes, default=0))
    return bounds


def verify(q, k, d, i):
    # The explicit evaluation below uses prime fields.
    assert q >= 2 and all(q % a for a in range(2, q))
    n, r = k * q, len(d) + 1
    assert 1 <= i < r <= k <= q and k - i < descendants(d, i)
    assert 1 + descendants(d, 1) <= n
    blocks = [tuple((j, sum(c * j**s for s, c in enumerate(coeffs)) % q)
                    for j in range(k)) for coeffs in product(range(q), repeat=i)]
    if i >= 2:
        blocks += [tuple((j, a) for a in range(k)) for j in range(k)]
    edges, links = set(), {}
    for block in blocks:
        for edge in combinations(block, r):
            assert edge not in edges
            edges.add(edge)
            for prefix in combinations(edge, i):
                links.setdefault(prefix, set()).update(set(edge) - set(prefix))
    assert len(edges) == (q**i + (k if i >= 2 else 0)) * comb(k, r)
    assert all(len(links[p]) == k - i for p in links)
    assert len(links) == len(blocks) * comb(k, i)
    assert len(edges) * comb(r, i) <= comb(n, i) * comb(k - i, r - i)
    if i == 2 and q == k:
        assert len(links) == comb(n, 2)
        assert len(edges) * comb(r, 2) == comb(n, 2) * comb(q - 2, r - 2)
    print((n, d, i), len(edges), len(links), tagged_ceiling(n, d))


def check_pair_maximum(blocks, n, t, r, s, maximum):
    """Search the host using the two least vertices of each candidate."""
    vertices = sorted(set().union(*blocks))
    assert len(vertices) == n
    pairs = Counter(p for b in blocks for p in combinations(b, 2))
    assert pairs == dict.fromkeys(combinations(vertices, 2), 1)
    host = {e for b in blocks for e in combinations(b, s)}
    expected = {f for b in blocks for f in combinations(b, r)}
    support = {p: set() for p in pairs}
    degree = Counter()
    for e in host:
        for p in combinations(e, 2):
            support[p].update(set(e) - set(p))
            degree[p] += 1
    assert max(degree.values()) == comb(t, s-2)
    found = set()
    for (x, y), remaining in support.items():
        # Every further vertex must lie in a host edge through this pair.
        for tail in combinations(sorted(z for z in remaining if y < z), r-2):
            f = (x, y) + tail
            if all(e in host for e in combinations(f, s)):
                found.add(f)
    assert found == expected
    a, b = divmod(n-1, t+1)
    assert len(found) == maximum
    assert maximum*r == n*(a*comb(t+1, r-1) + comb(b, r-1))
    print(f"On {n} points found {maximum} cliques of size {r} at host rank {s}.")


def check_translates():
    starter = [0, 1, 3, 8, 14]
    long = [sorted((x+y) % 23 for x in starter) for y in range(23)]
    leave = [sorted([y, (y+4) % 23]) for y in range(23)]
    check_pair_maximum(long + leave, 23, 3, 4, 3, 115)

    # Index (x, y) as x + 8*y in the two six-point starters.
    starters = [[0, 1, 10, 17, 22, 44], [0, 2, 8, 26, 41, 61]]
    long = [sorted(((z % 8 + x) % 8, (z // 8 + y) % 8) for z in base)
            for base in starters for x, y in product(range(8), repeat=2)]
    short = [sorted((x+i, y+j) for i, j in product([0, 4], repeat=2))
             for x, y in product(range(4), repeat=2)]
    check_pair_maximum(long + short, 64, 4, 4, 3, 1936)


def check_deleted_plane():
    """Reconstruct the host, then find its four-cliques independently."""
    lines = [[(x, (a*x + b) % 7) for x in range(7)]
             for a, b in product(range(7), repeat=2)]
    lines += [[(x, y) for y in range(7)] for x in range(7)]
    lines = [sorted(set(line) - {(0, 0)}) for line in lines]
    assert Counter(map(len, lines)) == {7: 48, 6: 8}
    check_pair_maximum(lines, 48, 5, 6, 4, 344)
    host = {e for line in lines for e in combinations(line, 3)}
    edges = {e for line in lines for e in combinations(line, 4)}
    assert (len(host), len(edges)) == (1840, 1800)
    degrees = Counter(p for e in host for p in combinations(e, 2))
    assert Counter(degrees.values()) == {4: 120, 5: 1008}
    vertices = sorted(set().union(*lines))
    assert len(vertices) == 48
    cliques = {f for f in combinations(vertices, 4)
               if all(e in host for e in combinations(f, 3))}
    assert cliques == edges
    assert Counter(v for f in edges for v in f) == dict.fromkeys(vertices, 150)
    print("Deleted plane: 1840 triples, 1800 four-cliques.")


if __name__ == "__main__":
    check_deleted_plane()
    check_translates()
    verify(7, 7, (2, 2, 2), 2)
    verify(7, 7, (1, 2, 3, 1), 3)
    verify(7, 5, (2, 2, 1), 2)
    verify(5, 4, (2, 1, 1), 1)
    assert tagged_ceiling(49, (2, 2, 2)) == [768, 576, 1728]
    assert 56 * comb(7, 4) == 1960
    parts = (14, 14, 14, 7)
    assert sum(parts) == 49 and max(parts) < 1 + descendants((2, 2, 2), 1)
    assert sum(comb(size, 4) for size in parts) == 3038

    # Sample all three rounding cases in the two-split family.
    for r in range(5, 17):
        for q in (256, 257, 729):  # 2**8, a prime, 3**6
            assert r*r <= q
            i = r - 2
            a = (q - r + 5) // 3
            d = (1,) * (r - 3) + (a, 2)
            assert q - r + 3 <= descendants(d, i) == 3*a <= q - r + 5 <= q
            assert q + 1 <= 1 + descendants(d, 1) == i + 3*a <= q + 3
            assert i + 2*a <= q and r + 1 <= q
            old = max(tagged_ceiling(q*q, d))
            new = q**i * comb(q, r)  # omit vertical blocks for the comparison
            assert 4 * r**(r - 2) * old <= q**(2*r - 2)
            assert 2 * r**(r - 2) * old <= new * factorial(r)
    print("Two-split comparison passed for 36 parameter choices.")
