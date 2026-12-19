"""Finite controls for SPARSE-RIM-LENGTHS.md. Run with Python 3."""

from itertools import product


def one_crossing(d, r):
    words = list(product((0, 1), repeat=r))
    m = 3 * d ** len(words)
    totals = {0}
    # Direct enumeration using the physical arc lengths.
    for row in range(r):
        ys, menu = set(), set()
        for x in range(m):
            value, y = divmod(x, 3)
            weight = 3
            for signs in words:
                value, digit = divmod(value, d)
                y += weight * (d - 1 - digit if signs[row] else digit)
                weight *= d
            ys.add(y)
            menu.update(1 + u + v for u in (x + 1, m - x) for v in (y + 1, m - y))
        assert len(ys) == m
        totals = {a + v for a in totals for v in menu}
    # Independently add the coordinate contributions digit by digit.
    # Reversing both arcs complements the input label and gives the same menu.
    arithmetic = set()
    for reverse in words:
        costs = {3 * r}
        weight = 1
        for base, flips in [(3, (0,) * r)] + [(d, w) for w in words]:
            fixed = sum(a != b for a, b in zip(reverse, flips))
            minimum = fixed * (base - 1)
            costs = {c + weight * (minimum + 2 * h) for c in costs
                     for h in range((r - fixed) * (base - 1) + 1)}
            weight *= base
        arithmetic.update(costs)
    assert totals == arithmetic
    assert len(totals) ** (2**r) >= m ** (2**r - 1)
    if d >= 128 * r:
        assert all(t < m // 3 or t & (t - 1) for t in totals)
    return d, r, m, len(totals)


def paired_arcs(positions, m):
    ring = m
    if len(positions) % 2:
        positions = positions + [m]
        ring += 1
    p = sorted(positions)
    assert len(p) == len(set(p)) and 0 <= p[0] <= p[-1] < ring
    length = sum(b - a for a, b in zip(p[::2], p[1::2]))
    # The other pairing takes precisely the complementary arcs.
    return length, ring - length


def selected_system(splits):
    # Labels in x order. Each boundary first separates in the indicated
    # block. Block r+1 means they only separate at the last trit.
    r = len(splits) + 1
    d = 1024
    x, y = [0] * r, [0] * r
    m, found, candidates = 1, False, []
    for block in range(1, r + 1):
        row = [0]
        for when in splits:
            row.append(row[-1] + (when < block))
        k = 1 + row[-1]
        assert len(set(x)) == len(set(y)) == k
        test = k <= block and block not in splits and not found
        if test:
            found = True
        # Exhaustive sign table on the occupied prefixes only. At the first
        # digit, give each new group a distinct label within its parent.
        for col, flips in enumerate(product((0, 1), repeat=k)):
            rank = 0
            for i in range(r):
                if i and splits[i - 1] == block:
                    rank += 1
                a = (31 * col + 53 * block + 7 * row[i] + 67 * rank) % d
                x[i] = d * x[i] + a
                y[i] = d * y[i] + (d - 1 - a if flips[row[i]] else a)
            m *= d
            if test:
                candidates.append(m)
    assert found
    z = [0]
    for when in splits:
        z.append(z[-1] + 1 if when > r else 0)
    if max(z) > 2:
        return 0
    x = [3 * a + b for a, b in zip(x, z)]
    y = [3 * a + b for a, b in zip(y, z)]
    m *= 3
    for p, q in product(paired_arcs(x, m), paired_arcs(y, m)):
        length = p + q + r
        # Locate the restriction using the actual computed length.
        assert any(min(length % (w * d), -length % (w * d)) <= 10 * r * w
                   for w in (m // c for c in candidates))
        assert length < m // 3 or length & (length - 1)
    return 4


def switch_cells():
    # Two cells, preserving each cell. T=8, H=10, u=2.
    g = 6144
    m = 2 * g
    assert 6 * 2**8 + 4 * (3 * 10)**2 < g
    p, q = list(range(m)), list(range(m))

    def interval(x):
        return {(x + j) % m for j in range(-9, 10)}

    def distance(a, b):
        return min((a - b) % m, (b - a) % m)

    # Any cycle using at least four links has length at least eight.
    # All violations are therefore two-link cycles of length below ten.
    count = 0
    for length in range(4, 10):
        for x in range(m):
            y = p[x]
            if not any(2 + i + distance(y, p[(x + i) % m]) == length
                       for i in range(1, length - 2)):
                continue
            # Exclude all points reachable with at most one link and
            # rim portions of length at most nine each. For this toy
            # case the separate girth check is automatic with four links.
            left, right = interval(x), interval(y)
            bad_left = left.union(*(interval(q[j]) for j in right))
            bad_right = right.union(*(interval(p[j]) for j in left))
            first = x // g * g
            a = next(f for f in range(first, first + g)
                     if f not in bad_left and p[f] not in bad_right)
            b = p[a]
            p[x], p[a], q[y], q[b] = b, y, a, x
            count += 1
    assert all(q[p[x]] == x and x // g == p[x] // g for x in range(m))
    assert min(2 + i + distance(p[x], p[(x + i) % m])
               for x in range(m) for i in range(1, 8)) >= 10
    return count


if __name__ == "__main__":
    for d, r in [(2, 1), (3, 2), (2, 3), (8, 2), (128, 1)]:
        print("radix, pairs, links, totals", one_crossing(d, r))
    print("within-cell switches", switch_cells())
    for r in range(1, 6):
        print("crossings, arc choices", r, sum(
            selected_system(split) for split in product(range(1, r + 2), repeat=r - 1)))
