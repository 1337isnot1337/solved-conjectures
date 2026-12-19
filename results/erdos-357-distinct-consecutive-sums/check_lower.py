"""Exact finite checks of the constructions in lower.md. Standard library only."""

from collections import Counter, defaultdict
from itertools import combinations, pairwise, product
from math import isqrt
from random import Random


def centers(m, rng):
    """Evaluate floor(F(i)) with U on a finite rational mesh."""
    p = isqrt(m - 1) + 1
    scale = 2**16
    u = [rng.randrange(scale + 1) for _ in range((m + p - 1) // p + 1)]
    z = []
    for i in range(m + 1):
        perturb = sum(c * max(p*p - (i - r*p)**2, 0)**2 for r, c in enumerate(u))
        z.append(100*m*i + 20*i*i + perturb // (scale*p*p))
    gaps = [b - a for a, b in pairwise(z)]
    assert 80*m <= min(gaps) <= max(gaps) <= 160*m
    assert all(20 <= b - a <= 60 for a, b in pairwise(gaps))
    return z


def hits(z):
    """Include both adjacent and separated intervals."""
    earlier = defaultdict(list)
    for k in range(1, len(z) - 1):
        for i in range(k):
            earlier[z[k] - z[i]].append((i, k))
        for l in range(k + 1, len(z)):
            d = z[l] - z[k]
            for delta in range(-2, 3):
                for i, j in earlier.get(d + delta, ()):
                    yield i, j, k, l


def configurations(z, old, width):
    """List forbidden partial assignments by the near-equality test."""
    m = len(z) - 1
    by_last = [set() for _ in range(m + 1)]
    types = Counter()
    for i, j, k, l in hits(z):
        choices = sorted({i, j, k} - {0})
        for offsets in product(range(width), repeat=len(choices)):
            x = {t: width*(z[t] - z[0]) + v for t, v in zip(choices, offsets)}
            for s in old if i == 0 else [x[i]]:
                v = x[j] + x[k] - s - width*(z[l] - z[0])
                if 0 <= v < width:
                    types[i == 0, j == k] += 1
                    by_last[l].add(tuple(zip(choices, offsets)) + ((l, v),))
    return by_last, types


def has_equal_sums(marks):
    diffs = [b - a for a, b in combinations(marks, 2)]
    return len(set(diffs)) != len(diffs)


def check(z, old, width):
    forbidden, types = configurations(z, old, width)
    x = list(old)
    assert old[-1] == 0 and -old[0] < width and not has_equal_sums(x)
    touched = 0
    for l in range(1, len(z)):
        for v in range(width):
            y = width*(z[l] - z[0]) + v
            bad = any(all(x[len(old) + t - 1] - width*(z[t] - z[0]) == u
                          for t, u in edge[:-1]) and edge[-1] == (l, v)
                      for edge in forbidden[l])
            assert bad == has_equal_sums(x + [y])
            if not bad:
                x.append(y)
                break
            touched += 1
        else:
            raise AssertionError("finite test ran out of choices")
    gaps = [b - a for a, b in pairwise(x)]
    assert all(0 < a < b for a, b in pairwise(gaps))
    return types, touched


if __name__ == "__main__":
    rng = Random(357)
    types = Counter()
    rejections = 0
    for m in (32, 48, 64, 80, 96):
        for _ in range(4):
            z = centers(m, rng)
            t, r = check(z, (-3, -2, 0), 6)
            types.update(t)
            rejections += r
    # All U_r zero and 2 z_35 = z_0 + z_65. Exercise size two as well.
    z = [7100*i + 20*i*i for i in range(72)]
    assert 2*z[35] == z[0] + z[65]
    t, r = check(z, (-3, -2, 0), 6)
    types.update(t)
    rejections += r
    assert len(types) == 4 and rejections > 0
    print("configurations by (old endpoint, repeated middle)", sorted(types.items()))
    print("rejected choices", rejections)
    z = centers(640, rng)
    for q in (1, 2, 3):
        counts = Counter(c for hit in hits(z) if hit[1] < hit[2]
                         for c in combinations(hit, q))
        print("max hits through", q, "indices:", max(counts.values()))
