"""Synthetic arithmetic checks for TWO-VERTEX-SEPARATORS.md, with no graph input."""

from collections import Counter
from fractions import Fraction
from random import Random


def sums(families):
    bits = 1
    for family in families:
        result = 0
        for x in family:
            result |= bits << x
        bits = result
    return bits


def covers(families, start, end):
    assert 0 <= start <= end
    mask = ((1 << (end - start + 1)) - 1) << start
    return sums(families) & mask == mask


def check(sets, p):
    k = len(sets)
    m = max(max(s) for s in sets)
    assert k >= 20 * p * m
    assert all(min(s) >= 2 and any(x + 1 in s for x in s) for s in sets)

    def mass(group):
        low = sum(map(min, group))
        high = sum(map(max, group))
        pos = sum(max(0, max(s) - 2 * min(s)) for s in group)
        return low, high, pos, pos + 2 * low - high

    a, b, x, y = mass(sets)
    if y > 12 * m:
        group = [s for s in sets if max(s) < 2 * min(s)]
        group.sort(key=lambda s: Fraction(max(s), min(s)))
        total = sum(map(min, group))
        power = 1 << ((total // 3).bit_length() - 1)
        prefix = []
        low = 0
        for s in group:
            prefix.append(s)
            low += min(s)
            if low > power:
                break
        assert len(prefix) >= 3 and 2 * low <= a
        assert power < low <= sum(map(max, prefix)) < 2 * power
        return "negative exclusion"

    wide = [s for s in sets if 2 * max(s) > 5 * min(s)]
    if len(wide) >= 6 * p * m:
        wide.sort(key=lambda s: max(s) - 2 * min(s))
        low, high, pos, _ = mass(wide[:m])
        assert high - low <= 3 * pos and 6 * p * pos <= x
        return "wide cost"

    regular = [s for s in sets if 2 * max(s) <= 5 * min(s)]
    regular.sort(key=lambda s: max(0, max(s) - 2 * min(s)))
    left = sorted(regular[:8 * m], key=max)
    right = sorted(regular[8 * m:14 * m], key=min)
    r = sum(map(max, left[:4 * m]))
    t = sum(map(min, right[:2 * m]))
    power = 1 << (r.bit_length() - 1)
    other = 1 << (t - 1).bit_length()
    upper = 0
    first = []
    for s in left:
        if upper + max(s) >= 2 * power:
            break
        upper += max(s)
        first.append(s)
    low, high, pos, _ = mass(first)
    assert 4 * m <= len(first) < 8 * m
    assert 2 * (low - m) > power and high < 2 * power

    lower = 0
    second = []
    for s in right:
        lower += min(s)
        second.append(s)
        if lower > other + m:
            break
    low2, high2, pos2, _ = mass(second)
    assert 2 * m < len(second) <= 6 * m
    assert low2 - m > other and high2 < 4 * other
    assert p * (pos + pos2) <= x
    if not (covers(first, power, power + m)
            and covers(second, 2 * other, 2 * other + m)):
        return "missing required ring interval"
    ell = power - low
    h = high2 - 2 * other - m
    assert min(ell, h) >= 0 and p * (2 * ell + h - 4 * m) <= x
    assert covers(sets, a + ell, b - h)
    return "two intervals and extension"


def cases(p):
    for m in range(3, 22):
        for a in range(2, m):
            yield [(a, a + 1, m)] * (20 * p * m)
    rng = Random(20261212)
    for _ in range(700):
        m = rng.randrange(3, 23)
        k = rng.randrange(20 * p * m, 24 * p * m + 1)
        mode = rng.randrange(4)
        sets = []
        for _ in range(k):
            a = rng.randrange(2, m if mode == 0 else max(3, m // 2 + 1))
            b = [rng.randrange(a + 1, m + 1), min(m, 2 * a),
                 min(m, rng.randrange(2 * a, 2 * a + 3)), m][mode]
            x = rng.randrange(a, b)
            sets.append({a, x, x + 1, b})
        yield sets


if __name__ == "__main__":
    for parameter in (2, 3):
        counts = Counter(check(family, parameter) for family in cases(parameter))
        assert sum(counts.values()) == 890 and len(counts) == 4
        print(parameter, sorted(counts.items()))
