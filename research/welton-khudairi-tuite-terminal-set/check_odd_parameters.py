"""Construct and check terminal sets in odd graphs for issue 869. No dependencies."""

from itertools import combinations, product
from math import comb


def choose(pool, k):
    return [sum(row) for row in combinations(pool, k)]


def build(s):
    """Represent an s-set by a bit mask. Each point has a distinct bit."""
    r = (s - 1) // 2
    h = r // 2
    points = [1 << i for i in range(2 * s + 1)]
    a, b, z = points[:s], points[s : 2 * s], points[-1]
    c, rest = a[: r - 1], a[r - 1 :]
    left, right = b[:r], b[r : 2 * r]
    picks = [sum(a), sum(b)]
    for y in (left, right):
        picks += [z | sum(c) | x | sum(y) for x in rest]
    if r == 2 * h and h >= 3 and h % 2:
        # Four corners. The three pairs of halves are
        # indexed by i, j and their parity, respectively.
        def side(group, bit):
            return sum(group[h * bit : h * (bit + 1)])

        star = [sum(c[: h - 2]) | x for x in c[h - 2 :]]
        for i, j in product(range(2), repeat=2):
            base = z | side(left, i) | side(right, j) | side(rest, i ^ j) | rest[-1]
            picks.extend(base | x for x in star)
        assert len(picks) == 2 * s + 8
        return picks, ["four corners"]
    factors = [(c, (r - 1) // 2), (rest, h + 1), (left, h), (right, h)]
    # Separate a nontrivial Johnson factor of rank 1 or 2.
    index = min((j for j in range(4) if factors[j][1]), key=lambda j: factors[j][1])
    active, rank = factors.pop(index)
    assert 1 <= rank <= 2
    fixed = z | (b[-1] if r % 2 else 0)
    bases = [fixed | sum(row) for row in product(*(choose(g, k) for g, k in factors))]
    log = []
    while bases:
        if len(active) <= rank + 1 or rank == 1:
            clique = choose(active, rank)
        else:
            clique = [active[0] | v for v in active[1:]]
        code = []
        for v in bases:
            if all((v ^ w).bit_count() == 2 * r for w in code):
                code.append(v)
                picks.extend(v | x for x in clique)
        log.append((len(bases), len(code), len(clique)))
        if len(clique) == comb(len(active), rank):
            break
        bases = [v for v in bases if all((v ^ w).bit_count() == 2 * (r - 1) for w in code)]
        active = active[1:]
    return picks, log


def check(s, expected):
    picks, log = build(s)
    lookup = set(picks)
    assert len(lookup) == len(picks) == expected
    assert all(x.bit_count() == s and x < 1 << (2 * s + 1) for x in picks)

    def dist(x, y):
        i = (x & y).bit_count()
        return min(2 * (s - i), 2 * i + 1)

    pairs = sorted(
        (dist(x, y), j, k) for j, x in enumerate(picks) for k, y in enumerate(picks[:j])
    )
    for i, j, k in combinations(range(len(picks)), 3):
        u, v, w = picks[i], picks[j], picks[k]
        a, b, c = sorted((dist(u, v), dist(v, w), dist(u, w)))
        assert a + b > c
    # Test every outside vertex in the actual Kneser metric.
    # Skip the work on later pairs once an endpoint witness is found.
    limit = 1 << (2 * s + 1)
    x = (1 << s) - 1
    count = 0
    while x < limit:
        if x not in lookup:
            if dist(x, picks[0]) == dist(x, picks[1]):
                ds = [dist(x, a) for a in picks]
                if not any(abs(ds[j] - ds[k]) == d for d, j, k in pairs):
                    raise ValueError(s, x)
            count += 1
        # Advance to the next integer with exactly s bits set.
        old = x & -x
        y = x + old
        x = y | (((x ^ y) // old) >> 2)
    assert count + len(picks) == comb(2 * s + 1, s)
    print(f"K({2*s+1},{s}) size {len(picks)}, outside {count}, stages {log}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for s, size in [(5, 18), (7, 24), (9, 38), (11, 37), (13, 34)]:
        check(s, size)
