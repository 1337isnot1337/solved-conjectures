"""Exact small examples for weighted-four-caps.md. No external packages."""

from fractions import Fraction
from itertools import combinations
from math import comb


def blocks(lengths):
    """Each block drops in y. Each subsequent block lies above all earlier ones."""
    lengths = tuple(lengths)
    base = sum(lengths) + 1
    points = []
    for length in lengths:
        start = len(points)
        for exponent in range(start + length, start, -1):
            points.append((len(points) + 1, base**exponent, 1))
    return points


def det(a, b, c):
    x, y, w = a
    u, v, t = b
    i, j, k = c
    return x * (v * k - t * j) - y * (u * k - t * i) + w * (u * j - v * i)


def check_chains(points, max_size, sign):
    """Bound the given type of chain by checking consecutive triples."""
    for row in combinations(points, max_size + 1):
        assert any(sign * det(*row[i : i + 3]) < 0 for i in range(len(row) - 2))


def check_weight(ordinary, anchors, s):
    """Check every weight s+1 subset by an affine monotone-chain hull test.

    A violation can lose ordinary vertices until its weight is s+1. The anchors
    alone weigh at most s. Every subset of a convex set is convex.
    """
    points = ordinary + [p for p, _ in anchors]
    # The last homogeneous coordinate K w - x - y is strictly positive.
    big = max(x + y for x, y, _ in ordinary) + 1
    normal = [big * w - x - y for x, y, w in points]
    assert min(normal) > 0
    order = range(len(points))
    for slope in range(comb(len(points), 2) + 1):
        position = [
            Fraction(x + slope * y, z) for (x, y, _), z in zip(points, normal)
        ]
        if len(set(position)) == len(points):
            break
    else:
        raise AssertionError("No separating projection")

    turns = {}
    for i, j, k in combinations(sorted(order, key=position.__getitem__), 3):
        d = det(points[i], points[j], points[k])
        assert d != 0
        turns[i, j, k] = 1 if d > 0 else -1

    def chain(row, sign):
        stack = []
        for i in row:
            while len(stack) > 1 and turns[stack[-2], stack[-1], i] != sign:
                stack.pop()
            stack.append(i)
        return len(stack)

    tests = 0
    for n in range(len(anchors) + 1):
        for subset in combinations(range(len(anchors)), n):
            need = s + 1 - sum(anchors[i][1] for i in subset)
            fixed = tuple(len(ordinary) + i for i in subset)
            for chosen in combinations(range(len(ordinary)), need):
                row = sorted(chosen + fixed, key=position.__getitem__)
                assert chain(row, 1) + chain(row, -1) - 2 < len(row)
                tests += 1
    return tests


def extend(ordinary, g):
    cluster = blocks(range(1, g + 1))
    # Negative slopes internally and positive slopes from the cluster to old points.
    tilt = 2 + max(y for _, y, _ in cluster)
    offset = 2 * (len(ordinary) + 1) * (
        max(y for _, y, _ in ordinary) + tilt * len(cluster) + 1
    )
    new = [(x - offset, y - tilt * x, 1) for x, y, _ in cluster]
    check_chains(new, g, 1)
    check_chains(new, 3, -1)
    for a, b in combinations(new, 2):
        assert all(det(a, b, v) > 0 for v in ordinary)
    for i, j in combinations(ordinary, 2):
        assert all(det(a, i, j) * (j[1] - i[1]) > 0 for a in new)
    return new + ordinary


def second_points(points):
    """All restrictions of one example, in each choice of coordinate order."""
    counts = [0, 0, 0]
    for reflected in (False, True):
        data = sorted((y, x, z) if reflected else (x, y, z) for x, y, z in points)
        full = (1 << len(data)) - 1

        def chains(size, sign):
            out = []
            for row in combinations(range(len(data)), size):
                if all(
                    sign * det(data[i], data[j], data[k]) > 0
                    for i, j, k in combinations(row, 3)
                ):
                    out.append((sum(1 << i for i in row), 1 << row[1]))
            return out

        cups = {k: chains(k, 1) for k in (4, 5, 6, 7)}
        caps = {k: chains(k, -1) for k in (4, 5)}
        assert not caps[5] and not cups[7]
        for mask in range(full + 1):
            counts[0] += 1
            for k in (6, 5):
                seconds = 0
                for selection, bit in cups[k]:
                    if selection & mask == selection:
                        seconds |= bit
                if seconds:
                    counts[7 - k] += 1
                ys = [v[1] for i, v in enumerate(data) if seconds & (1 << i)]
                assert all(a < b for a, b in zip(ys, ys[1:]))
                assert len(ys) <= (6 if k == 6 else 10)
                assert not any(m & seconds == m for m, _ in cups[4])
                if k == 6:
                    assert not any(m & seconds == m for m, _ in caps[4])
                mask &= ~seconds
                assert not any(m & mask == m for m, _ in cups[k])
            assert mask.bit_count() <= 20
    assert min(counts) > 0
    print("restrictions, nonempty second sets for six and five", *counts)


def main():
    counts = [0, 0, 0]
    for s in range(4, 8):
        for g in range(1, s - 2):
            ordinary = blocks([*range(g + 1, s), 1])
            assert len(ordinary) == comb(s, 2) + 1 - comb(g + 1, 2)
            check_chains(ordinary, 3, -1)
            anchors = [((0, -1, 0), s - g - 2), ((-1, 0, 0), g)]
            weighted = check_weight(ordinary, anchors, s)
            expanded = extend(ordinary, g)
            assert len(expanded) == comb(s, 2) + 1
            check_chains(expanded, 3, -1)
            unweighted = check_weight(expanded, [], s)
            print(s, g, len(ordinary), weighted, unweighted)
            counts[0] += 1
            counts[1] += weighted
            counts[2] += unweighted
    print("splits, weighted tests, expanded tests", *counts)
    second_points(blocks([3, 4, 5, 1]))
    sweep = [(-2, 5), (1, 0), (2, -1), (3, 1), (4, 4), (5, 8), (10, 9), (20, 10)]
    sample = [(x, y, 1) for x, y in sweep]
    check_weight(sample, [((0, -1, 0), 2), ((-1, 0, 0), 2)], 6)
    second_points(sample)

    # The weighted assumptions allow the residual junction from Schroeder 4.3.
    ys = (1000, 100, 10, 1, 0, 11, 20, 28)
    points = [(x, y, 1) for x, y in enumerate(ys, 1)]
    assert all(det(*triple) > 0 for triple in combinations(points[:5], 3))
    assert all(det(*triple) < 0 for triple in combinations(points[4:], 3))
    checked = check_weight(points, [((0, -1, 0), 2), ((-1, 0, 0), 2)], 6)
    assert checked == 176
    print("junction selections", checked)


if __name__ == "__main__":
    main()
