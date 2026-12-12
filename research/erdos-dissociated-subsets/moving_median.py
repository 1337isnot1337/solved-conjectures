"""Finite receipts for MOVING-MEDIAN.md. Standard library, integer arithmetic."""

from itertools import combinations


def threshold(prefix):
    half = (len(prefix) - 1) // 2
    return sum(prefix[-1 - half:]) - sum(prefix[:half])


def select(points, steps):
    chosen = [0]
    for _ in range(steps):
        cutoff = threshold(chosen)
        chosen.append(next(x for x in points if x > cutoff))
    return chosen


def check_sums(values, balanced=False):
    sums = {(0, 0)}
    for x in values:
        shifted = {(s + x, size + int(balanced)) for s, size in sums}
        assert sums.isdisjoint(shifted)
        sums.update(shifted)


def coefficients(steps):
    weights = []
    for position in range(steps):
        prefix = [0]
        for j in range(steps):
            prefix.append(threshold(prefix) + int(j == position))
        weights.append(threshold(prefix))
    return sorted(weights, reverse=True)


def check_constants():
    values = [0, 1]
    for j in range(1, 21):
        values.append(2 * values[-1] - values[(j - 1) // 2])
    v = [a - 1 for a in values[1:]]
    assert v[:11] == [0, 1, 3, 6, 12, 23, 45, 87, 171, 336, 666]
    assert 3 * v[9] < 2 * (2**9 - 1)
    assert 3 * v[8] < 2 * 511
    assert v[20] == 664635 and 157 * v[20] < 100 * (2**20 - 1)
    for j in range(len(v)):
        assert sum(coefficients(j)) == v[j]


def check_fixed_center():
    ends = [0, 1, 3, 6, 7, 8, 11]
    points = ends + list(range(13, 64)) + [76 - x for x in reversed(ends)]
    assert len(points) == 65
    lengths = []
    for center in points:
        total = count = 0
        for d in sorted(abs(x - center) for x in points):
            if d > total:
                count += 1
                total += d
        lengths.append(count)
    assert max(lengths) == 6
    chosen = select(points, 7)
    assert chosen == [0, 1, 3, 6, 11, 20, 37, 73]
    check_sums(chosen, balanced=True)


def check_extractions():
    # Enumerate all integer patterns with minimum 0 and maximum at most 12.
    weights = [coefficients(j) for j in range(6)]
    totals = [0, 0]
    for size in range(1, 13):
        for inside in combinations(range(1, 13), size):
            y = (0,) + inside
            d = y[-1]
            gaps = sorted((b - a for a, b in zip(y, inside)), reverse=True)
            previous = 0
            for k in range(1, min(5, size) + 1):
                if previous >= d:
                    break
                bound = sum(c * g for c, g in zip(weights[k], gaps))
                chosen = select(y, k)
                assert threshold(chosen) <= bound
                top = max(d, bound) + 1
                check_sums([top - a for a in chosen])
                totals[0] += 1
                if bound < d:
                    check_sums([2 * (d - a) + 1 for a in chosen + [d]])
                    totals[1] += 1
                previous = bound
    return totals


if __name__ == "__main__":
    check_constants()
    check_fixed_center()
    positive, odd = check_extractions()
    print(f"Constants and 65-point obstruction passed. {positive} positive and {odd} odd extractions.")
