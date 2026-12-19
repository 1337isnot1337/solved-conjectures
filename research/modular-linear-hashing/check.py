"""Finite cross-checks for the rich progression argument, using exact arithmetic."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from math import gcd, isqrt


def check_overlaps():
    # A common initial point produces real overlap, including noncoprime strides.
    p, length, k = 4099, 99, 64
    assert all(p % j for j in range(2, isqrt(p) + 1)) and k * length <= 2 * p
    multipliers = range((k + 15) // 16, k // 8 + 1)
    steps = {s * pow(t, -1, p) % p for s in (1, -1) for t in multipliers}
    full = {d: [(4071 + i * d) % p for i in range(length)] for d in steps}
    selected = {d: {x for i, x in enumerate(row) if (i * 37 + d) % length < k}
                for d, row in full.items()}
    assert all(len(points) == k for points in selected.values())
    uses = Counter(x for points in selected.values() for x in points)
    keys = set(uses)
    m, n = len(steps), len(keys)
    keep = {x for x in keys if 4 * n * uses[x] >= m * k}
    good = {d for d in steps if 2 * len(selected[d] & keep) >= k}
    assert 2 * len(good) >= m

    groups = defaultdict(dict)
    for d in good:
        for t in multipliers:
            groups[t * d % p][t] = d

    total_points = total_cost = overlaps = 0
    weights = Counter()
    labels = {}
    ratios = set()
    for s, rows in groups.items():
        for t, d in rows.items():
            cost = [1] * t
            for other, e in rows.items():
                if other == t:
                    continue
                common = set(full[d]) & set(full[e])
                classes = {i % t for i, x in enumerate(full[d]) if x in common}
                assert len(classes) <= gcd(t, other)
                overlaps += len(classes) > 1
                for r in classes:
                    cost[r] += 1
            total_cost += sum(cost)
            for r in range(t):
                indices = [i for i in range(r, length, t)
                           if full[d][i] in selected[d] & keep]
                if len(indices) < 3:
                    continue
                total_points += len(indices)
                for i, j in permutations(indices, 2):
                    u = next(z for z in indices if z != i and z != j)
                    a, b, c = (full[d][z] for z in (i, j, u))
                    h, offset = (j - i) // t, (u - i) // t
                    assert 0 < abs(h) * k <= 16 * length and (b - a - h * s) % p == 0
                    assert 0 < abs(offset) * k <= 16 * length
                    assert labels.setdefault((a, b, h, offset), s) == s
                    ratio = offset * pow(h, -1, p) % p
                    assert ratio not in (0, 1) and (a + ratio * (b - a)) % p == c
                    ratios.add(ratio)
                    weights[s, a, b] += Fraction(1, cost[r])

    assert overlaps > 0 and max(weights.values()) <= 1
    assert 3 * total_cost * sum(weights.values()) >= 2 * total_points**2
    pairs = Counter((a, b) for s, a, b in weights)
    assert len(labels) >= sum(weights.values())

    # Recount the common-neighbor squares from both sides on several graphs.
    for ratio in sorted(ratios)[:3] + sorted(ratios)[-3:]:
        degree = Counter()
        squares = incidences = 0
        for b in keys:
            neighbors = {a for a in keys if (a + ratio * (b - a)) % p in keys}
            degree.update(neighbors)
            counts = [len(points & neighbors) for points in selected.values()]
            incidences += sum(counts)
            squares += sum(u * u for u in counts)
        assert incidences == sum(uses[a] * degree[a] for a in keys)
        assert incidences**2 <= m * n * squares
        assert squares <= m * k * n + 2 * k * length * n**2
    return len(pairs), len(labels), len(ratios), overlaps


def check_affine_bound():
    """Test (4) with wrapped progressions and arbitrary selected subsets."""
    trials = 0
    for p in (5, 7, 11, 13):
        for bitmask in range(1, (1 << p) - 1):
            if not (bitmask & 1) or bitmask == 1:
                continue
            keys = {a for a in range(p) if (bitmask >> a) & 1}
            n = len(keys)
            length = p // 2
            # All nonzero steps or one of two complementary step subsets.
            steps = [d for d in range(1, p)
                     if bitmask % 3 == 0 or (d + bitmask) % 2 == 0]
            m = len(steps)
            ratio = 2 + bitmask % (p - 2)
            left_square = right_square = direct = coincidences = 0
            for d in steps:
                origin = (p - 1 - bitmask * d) % p
                delta = (1 - ratio) * d % p
                selected = {
                    (origin + i * d) % p for i in range(length)
                    if i % 3 != bitmask % 3
                } & keys
                direct += sum(((1 - ratio) * a + ratio * b) % p in keys
                              for a in selected for b in keys)
                left = Counter((c + j * delta) % p
                               for c in keys for j in range(length))
                right = Counter((ratio * b + (1 - ratio) * origin + t * delta) % p
                                for b in keys for t in range(2 * length))
                coincidences += sum(value * right[z] for z, value in left.items())
                left_square += sum(value**2 for value in left.values())
                right_square += sum(value**2 for value in right.values())
            assert length * direct <= coincidences
            assert coincidences**2 <= left_square * right_square
            for width, square in ((length, left_square), (2 * length, right_square)):
                assert square <= m * n * width + n**2 * width * (width - 1)
            assert left_square * right_square <= (2 * length * n * (m + n * length))**2
            trials += 1
    return trials


def check_hash_map():
    trials = 0
    for p in (5, 7, 11, 13, 17):
        for n in range(2, p):
            keys = {i * (p - 2) % p for i in range(n)}
            length = (p + n - 1) // n
            for u in range(1, p):
                d = n * pow(u, -1, p) % p
                richest = max(sum((x + i * d) % p in keys for i in range(length))
                              for x in range(p))
                for v in range(p):
                    bins = Counter((u * a + v) % p % n for a in keys)
                    assert max(bins.values()) <= richest
                    trials += 1
    return trials


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization to enable the assertions.")
    pairs, labels, ratios, overlaps = check_overlaps()
    print(f"{pairs} pairs, {labels} labeled pairs, {ratios} ratios, {overlaps} multiclass overlaps")
    print(f"{check_affine_bound()} translated-interval tests")
    print(f"{check_hash_map()} affine hash maps checked")
