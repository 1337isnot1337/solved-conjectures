"""Check classwise minimum-cut traces and the two-prefix extraction used for shores."""

from collections import Counter
from itertools import combinations
from math import comb


def check_cut_classes(n, edges):
    full = (1 << n) - 1
    cuts = []
    for shore in range(2, full, 2):
        width = sum(((shore >> u) ^ (shore >> v)) & 1 for u, v in edges)
        cuts.append((shore, width))
    classes = {}
    for v in range(n):
        signature = tuple((shore >> v) & 1 for shore, k in cuts if k <= 2)
        classes[signature] = classes.get(signature, 0) | (1 << v)
    for sites in classes.values():
        root = sites & -sites
        traces = set()
        for shore, k in cuts:
            if k != 3:
                continue
            part = (full ^ shore if shore & root else shore) & sites
            if part:
                traces.add(part)
        assert all(not (a & b and a & ~b and b & ~a) for a, b in combinations(traces, 2))
    return set(classes.values())


def check_graphs():
    count = 0
    for n in range(2, 6):
        potential = list(combinations(range(n), 2))
        for mask in range(1 << len(potential)):
            edges = [e for j, e in enumerate(potential) if mask & (1 << j)]
            check_cut_classes(n, edges)
            count += 1
    theta = [(u, v) for u in (0, 1) for v in (2, 3, 4)]
    assert 3 in check_cut_classes(5, theta)
    return count


def witnessed_steps(points, coordinates):
    result = []
    for index, (left, right) in enumerate(zip(points, points[1:]), 1):
        for c in coordinates:
            if left[c] != right[c]:
                result.append((index, c))
                break
    return result


def spaced(points, steps, coordinate):
    changes = [i for i, c in steps if c == coordinate]
    return [points[0], *(points[i] for i in changes[3::4])]


def check_extraction(pattern, d, m):
    k = 4 * d * m ** 2 + 1
    length = 8 * d * k + 1
    row = [0] * (2 * d)
    points = [tuple(row)]
    for i in range(length - 1):
        row[pattern[i % len(pattern)]] += 1
        points.append(tuple(row))
    steps = witnessed_steps(points, range(2 * d))
    first, _ = Counter(c for _, c in steps).most_common(1)[0]
    first_sample = spaced(points, steps, first)
    assert len(first_sample) >= k + 1
    other = range(d) if first >= d else range(d, 2 * d)
    steps = witnessed_steps(first_sample, other)
    if len(steps) >= 4 * d * (m - 1):
        second, _ = Counter(c for _, c in steps).most_common(1)[0]
        sample = spaced(first_sample, steps, second)[:m]
        assert all(b[second] - a[second] >= 4 for a, b in zip(sample, sample[1:]))
    else:
        levels = [tuple(p[c] for c in other) for p in first_sample]
        level, _ = Counter(levels).most_common(1)[0]
        sample = [p for p, value in zip(first_sample, levels) if value == level][:m]
    assert len(sample) == m
    assert all(b[first] - a[first] >= 4 for a, b in zip(sample, sample[1:]))


if __name__ == '__main__':
    graphs = check_graphs()
    for d in range(1, 5):
        for pattern in ((0,), tuple(range(d)), tuple(range(2 * d)),
                        (0,) * 10 + (d,), (d,) * 11 + (0,), tuple(reversed(range(2 * d)))):
            check_extraction(pattern, d, 6)
    assert all(comb(1000, l) > 6000 * comb(998, l - 2) for l in (4, 12))
    print(f'Classwise laminarity passed on {graphs} graphs and the noninduced theta class')
    print('Two-prefix sampling and both anchor counts passed')
