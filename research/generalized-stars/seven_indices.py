"""Coordinate orders and strict examples for the two rank-seven index constructions."""

from itertools import permutations, product
from math import prod

from examples import bound


def check_orders(n, degrees, widths, labels, target):
    """Each coordinate exposes a set of independent symbols."""
    assert prod(degrees) < n
    assert set.union(*labels) == set(widths)
    assert 2 * prod(widths.values()) >= target
    assert all(prod(widths[k] for k in label) <= n for label in labels)
    count = 0
    for order in permutations(range(7)):
        known = set()
        for i, x in enumerate(order[:-1]):
            known.update(labels[x])
            if degrees[i] == 1:
                continue
            if any(prod(widths[k] for k in labels[y] - known) <= prod(degrees[i:j])
                   for j, y in enumerate(order[i+1:], i+1)):
                break
        else:
            raise AssertionError((n, degrees, order))
        count += 1
    return count


def four(n, d):
    """The first three coordinates are X, the fourth is Z."""
    assert min(d[0], d[1], d[2], d[4]) > 1
    m = d[1] * d[2]
    w = prod(d[:5])
    v = min(prod(d[:3]), prod(d[2:5]))
    target = n**3 * w * m**2 * v
    if w * v > m * n:
        assert target <= n * w**6
        return 0, target
    widths = dict(enumerate([m, m, m, v, n, n, n, w // m]))
    labels = [{i, 7} if i < 4 else {i} for i in range(7)]
    assert prod(widths.values()) == target
    return check_orders(n, d, widths, labels, target), target


def five(n, d):
    """The first three coordinates are X, the next two are Y."""
    assert min(d[1:5]) > 1
    m = d[2] * d[3]
    a, b = d[1] * m * min(d[0], d[4]), d[4] * m
    target = n**3 * a * b * m**2
    if b > a:
        assert target <= n**3 * b**4
        return 0, target
    widths = dict(enumerate([m, m, m, a, a, n, n, n // a, b // m]))
    labels = [{i, 7, 8} if i < 3 else {i, 7} if i < 5 else {i} for i in range(7)]
    return check_orders(n, d, widths, labels, target), target


def previous(n, d):
    """Polynomial, common-index and grouped-sum rows in rank seven."""
    rows = [bound(7, n, d)]
    for b in (4, 5, 6):
        c = 7 - b
        if prod(d[c-1:b]) > 1:
            rows.append(n**c * prod(d[c-1:b])**b * prod(d[i]**i for i in range(c-1)))
    if min(d[2:4]) > 1:
        a, b = d[2:4]
        rows.extend((n**4 * a * b**2 * min(a, b), n**4 * a**2 * b))
    if min(d[1:4]) > 1:
        rows.append(n**5 * min(d[1:4]) * min(d[2:4]))
    if min(d[:4]) > 1:
        rows.append(n**5 * min(d[:4]) * d[3])
    return max(rows)


def main():
    orders = 0
    for i, j in product((1, 2), repeat=2):
        for d, design in [([2, 3, 5, i, 2, j], four), ([i, 5, 2, 3, 2, j], five)]:
            orders += design(7 * prod(d) + 1, d)[0]
    assert four(37, [3, 2, 2, 1, 3, 1])[0] == 0
    assert five(49, [1, 2, 2, 2, 3, 1])[0] == 0
    for design, h, e, best in [(four, 31, (1, 2, 18, 0, 3, 0), 178),
                               (five, 52, (0, 4, 13, 18, 1, 0), 285)]:
        n, d = 2**h, [2**u for u in e]
        count, size = design(n, d)
        assert count and size == 2**best and previous(n, d) == 2**(best - 1)
        orders += count
    n, d = 2**53, [2**u for u in (1, 3, 28, 8, 1, 0)]
    count, size = five(n, d)
    assert count and size == 2**308
    other_count, other_term = four(n, d)
    assert previous(n, d) == 2**307 and other_term <= 2**307
    assert other_count
    orders += other_count
    assert n**3 * d[1] * (d[2] * d[3])**4 * d[4] == 2**307
    orders += count

    # Both shared-index constructions can win when all six degrees grow.
    for h, e, prior, four_exp, five_exp in [
        (198, (6, 10, 133, 1, 14, 1), 1191, 1192, 1160),
        (245, (7, 7, 148, 34, 1, 1), 1471, 1404, 1472),
    ]:
        n, d = 2**h, [2**u for u in e]
        assert min(d) > 1 and previous(n, d) == 2**prior
        for design, exponent in ((four, four_exp), (five, five_exp)):
            count, size = design(n, d)
            assert count and size == 2**exponent
            orders += count
        assert max(four_exp, five_exp) > prior and four_exp != five_exp
    print("Verified", orders, "coordinate orders, two fallback cases and five strict gains")


if __name__ == "__main__":
    main()
