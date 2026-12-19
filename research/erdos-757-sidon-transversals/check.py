"""Small, exhaustive checks of the pairing statements. Run with Python 3.10+."""

from functools import cache
from itertools import combinations


def progressions(points):
    for four in combinations(points, 4):
        assert len({b - a for a, b in combinations(four, 2)}) >= 5
    return [(i, j, k) for i, j, k in combinations(range(len(points)), 3)
            if points[i] + points[k] == 2 * points[j]]


def check(n, triples):
    m = len(triples)
    all_edges = (1 << m) - 1
    edges = [sum(1 << i for i in e) for e in triples]
    stars = [sum(1 << j for j, e in enumerate(triples) if i in e) for i in range(n)]
    assert n - m in (1, 2)
    assert all(1 <= s.bit_count() <= 3 for s in stars)
    assert all(e.bit_count() == 3 for e in edges)
    assert all((e & f).bit_count() <= 1 for e, f in combinations(edges, 2))

    def sparse(start, support, k):
        for j in range(start, m):
            points = support | edges[j]
            if k + 1 < m:
                assert points.bit_count() >= k + 3
                sparse(j + 1, points, k + 1)

    sparse(0, 0, 0)
    neighbours = [stars[a] | stars[b] | stars[c] for a, b, c in triples]
    reached = 1
    while True:
        old = reached
        for i in range(m):
            if reached & (1 << i):
                reached |= neighbours[i]
        if old == reached:
            break
    assert reached == all_edges

    def bits(mask):
        while mask:
            bit = mask & -mask
            yield bit
            mask ^= bit

    @cache
    def cover(mask):
        if not mask:
            return 0
        return 1 + min(cover(mask & ~stars[v]) for v in triples[mask.bit_length() - 1])

    @cache
    def defect(mask):
        if not mask:
            return 0
        i = mask.bit_length() - 1
        rest = mask ^ (1 << i)
        best = 1 + defect(rest)
        for b in bits(rest & neighbours[i]):
            best = min(best, defect(rest ^ b))
        return best

    # Check the simultaneous contacts, allowing a missed vertex to be
    # assigned to a star only if this preserves the maximum pair count.
    @cache
    def assign(mask, centres):
        if not defect(mask):
            return True
        i = mask.bit_length() - 1
        rest = mask ^ (1 << i)
        for b in bits(rest & neighbours[i]):
            if defect(rest ^ b) == defect(mask) and assign(rest ^ b, centres):
                return True
        if defect(rest) + 1 == defect(mask):
            for v in bits(centres):
                if stars[v.bit_length() - 1] & neighbours[i] and assign(rest, centres ^ v):
                    return True
        return False

    def choices(mask, centres, start):
        yield centres, mask
        for i in range(start, n):
            star = stars[i]
            if star.bit_count() == 3 and mask & star == star:
                yield from choices(mask ^ star, centres | (1 << i), i + 1)

    tau = cover(all_edges)
    paired = set()
    tried = nontrivial = 0
    for centres, mask in choices(all_edges, 0, 0):
        tried += 1
        h, d = centres.bit_count(), defect(mask)
        assert h - d <= m - 2 * tau
        if h >= d > 0:
            assert assign(mask, centres)
            nontrivial += 1
        if not d:
            paired.add(h)
            if h >= 2:
                for x in bits(centres):
                    restored = mask | stars[x.bit_length() - 1]
                    assert any(not defect(restored | stars[y.bit_length() - 1])
                               for y in bits(centres ^ x))
    assert paired == set(range(m % 2, m - 2 * tau + 1, 2))
    print(n, m, tau, tried, nontrivial, sorted(paired))


if __name__ == "__main__":
    assert __debug__, "run without -O"
    print("n m tau admissible simultaneous paired-sizes")
    check(3, [(0, 1, 2)])
    check(7, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (2, 4, 6)])
    # Realizations of classes 7 and 8 at n=14 in Gilson's near-tight data.
    check(14, progressions([0, 166, 232, 332, 358, 359, 384, 432, 464,
                            480, 569, 602, 718, 972]))
    check(14, progressions([0, 112, 148, 187, 224, 226, 228, 261, 296,
                            324, 344, 364, 536, 728]))
    for n in (11, 20):
        check(n, [(i, (i + 1) % n, (i + 3) % n) for i in range(1, n)])
