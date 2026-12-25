"""Exact finite checks for the quadratic Property B compression argument."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def cells_and_symbols(word):
    cells = frozenset(v for v in word if v >= 0)
    r, w = word.count(-1), word.count(-2)
    d = len(word) - r - w - len(cells)
    return cells, r, w, d


def projections(n, q):
    # Densities 3/4, 3/8 have surplus 1/8. Use t = 1/2 to test
    # the moment identities away from the small asymptotic parameters.
    A, B, t = F(23, 32), F(11, 32), F(1, 2)
    pr, pb = t * A / n, t * B / n
    pc = (1 - pr - pb) / q
    counts = Counter()
    for word in product(range(-2, q), repeat=n):
        _, r, w, d = cells_and_symbols(word)
        counts[r, w, d] += 1

    def weight(r, w, d):
        return counts[r, w, d] * pr**r * pb**w * pc ** (n - r - w)

    def bound(z):
        return prod(1 + (z - 1) * F(j, q) for j in range(n))

    assert sum(weight(*key) for key in counts) == 1
    for z in (F(1, A), F(1, B), F(32)):
        exact = sum(c * z**d for (r, w, d), c in counts.items() if not r + w)
        assert exact / q**n <= bound(z)
    for index, z in enumerate((1 / A, 1 / B)):
        terms = [key for key in counts if key[1 - index] == 0]
        bare = sum(weight(*key) * z ** key[index] for key in terms)
        assert bare == (1 - t * (A + B - 1) / n) ** n
        joint = sum(weight(*key) * z ** sum(key) for key in terms)
        assert joint <= bare * bound(z)
    full = sum(weight(*key) * 32 ** sum(key) for key in counts)
    assert full <= (1 + 31 * t * (A + B) / n) ** n * bound(32)
    return sum(counts.values())


def subsets(s, k):
    return [frozenset(c) for c in combinations(range(s), k)]


def cover(s, threshold, k):
    # Build a hitting family by adding the first k-set of each unhit target.
    family = []
    for target in subsets(s, threshold):
        if not any(e <= target for e in family):
            family.append(frozenset(sorted(target)[:k]))
    return family


def check_extensions():
    # Conditional on the majority being red, a bad 4-set has >= 3 red
    # points. The good 8-set has >= 3 of each color. Test the extension
    # logic with cutoff 1 so that both rules occur on a three-point edge.
    red = subsets(4, 3) + subsets(4, 4)
    blue = [s for b in (3, 4, 5) for s in subsets(8, b)]
    small = {k: cover(4, 3, k) for k in range(2)}
    large = {k: cover(8, 3, k) for k in range(4)}
    # A missing witness really does break the test at the tight threshold.
    assert not any(e <= large[3][0] for e in large[3][1:])
    total = 0
    for word in product(range(-2, 2), repeat=3):
        cells, r, w, d = cells_and_symbols(word)
        k = 3 - len(cells)
        assert k == r + w + d
        for mask in range(4):
            red_cells = {v for v in range(2) if mask >> v & 1}
            all_red = not w and cells <= red_cells
            all_blue = not r and cells.isdisjoint(red_cells)
            if not (all_red or all_blue):
                continue
            for first, second in product(red, blue):
                if all_red:
                    if k <= 1:
                        assert any(e <= first for e in small[k])
                    else:
                        assert any(e.isdisjoint(second) for e in large[k])
                if all_blue:
                    assert any(e <= second for e in large[k])
                total += 1
    return total


def check_balanced():
    for n in range(2, 10):
        for N in range(2 * n, 4 * n + 1):
            v = N + N % 2
            p = F(comb(N // 2, n) + comb(N - N // 2, n), comb(N, n))
            assert p == F(1, 2 ** (n - 1)) * prod(
                1 - F(j, v - j) for j in range(n)
            )
            for r in range(N + 1):
                assert p <= F(comb(r, n) + comb(N - r, n), comb(N, n))


if __name__ == "__main__":
    maps = sum(projections(n, q) for n in range(2, 6) for q in range(1, 5))
    cases = check_extensions()
    check_balanced()
    print(f"Passed {maps} maps, {cases} extension cases and balanced-count checks.")
