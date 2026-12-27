#!/usr/bin/env python3
"""Finite checks for the written order-four argument (Python 3.10+).

The masks, schedules and small word alphabets are enumerated. Seeded examples
test signed carries and integer classes with synthetic low representatives.
These checks do not build the cyclic groups, validator or infinite basis.
"""
from itertools import combinations, combinations_with_replacement, product
from math import isqrt
from random import Random


Q, L = 1 << 24, 4  # u = 2 for the digit arithmetic alone
M, R, B = 77, 340, 13  # sample m, R' and b
H, Z = M * Q**L, 4 * (R + M)


def check_marks_and_defects():
    cases = [(h, copies, carry) for h in (4, 5)
             for copies in range(1, h) for carry in range(1-h, h)]
    for h, copies, carry in cases:
        digit = (4 * (h + 1)) // copies
        assert 2 * (2 * h - 2 - copies) < 4 * h
        assert 2 * (h + 1) <= copies * digit + carry <= 6 * (h + 1)

    # The minimum number of good locations occurs at maximal mask sizes.
    def masks(size):
        return [sum(1 << j for j in js) for js in combinations(range(12), size)]

    pairs, exceptions = masks(2), masks(5)
    bad = [p | t for p, t in product(pairs, exceptions)]
    assert min(12 - mask.bit_count() for mask in bad) == 5
    assert min(12 - (mask | r).bit_count() for mask, r in product(bad, pairs)) == 3
    print(len(cases), "mark/carry cases,", len(bad) * len(pairs), "defect triples")


def check_guards():
    # One short and two long rows. The last row has no version dependence.
    rows = [(3, (0, 3, 5)), (4, (0, 6)), (4, (0,))]
    labels = [(row, v, j) for row, (size, versions) in enumerate(rows)
              for v in versions for j in range(size)]
    separated = 0
    for n in range(1, 7):
        # Repeating an occurrence leaves its set of occupied positions unchanged.
        for group in combinations(labels, n):
            used = {}
            for row, v, j in group:
                used.setdefault((row, v), set()).add(j)
            if any(len(js) == rows[row][0] for (row, _), js in used.items()):
                continue
            sample = 0
            for (r, v), (s, w) in combinations(used, 2):
                if r == s:
                    sample |= (v ^ w) & -(v ^ w)  # one distinguishing bit
            assert sample.bit_count() <= 15
            table = {(r, v & sample): min(set(range(rows[r][0])) - js)
                     for (r, v), js in used.items()}
            assert len(table) == len(used)
            assert all(table[r, v & sample] != j for r, v, j in group)
            separated += 1
    display = Q // 1000
    assert all(50 < (3 - k) * display < Q - 50 for k in range(3))
    assert all(50 < Q // 2 - k * display < Q - 50 for k in range(7))
    print(separated, "incomplete guard lists separated")


def check_resets():
    slots = [None] + [(size, j) for size in (3, 4) for j in range(size)]
    longest = 0
    windows = 0
    for pair in combinations_with_replacement(slots, 2):
        # None represents an old singleton. Position 12 is never a reset.
        resets = {j for j in range(12)
                  if all(p is None or j % p[0] != p[1] for p in pair)}
        assert len(resets) >= 4
        for start in range(13):  # all phases, including crossings of a block end
            gap = next(k for k in range(13) if (start + k) % 13 in resets)
            longest = max(longest, gap)
            windows += 1
    assert longest <= 3
    print(windows, "reset windows, maximum interval length", longest)


def check_words():
    reads = 0
    # Every symbol or product sum lies between 0 and 18. Test recovery
    # with all incoming carries and all outgoing carries giving |e| < 6Q.
    for total, cin, cout in product(range(19), range(-50, 51), range(-6, 7)):
        e = cin + 1000 * total - Q * cout
        if abs(e) < 6 * Q:
            choices = [(s, (1000 * s - e + Q // 2) // Q) for s in range(19)
                       if abs((1000 * s - e + Q // 2) % Q - Q // 2) <= 50]
            assert choices == [(total, cout)]
            reads += 1

    pairs = pivots = equal = 0
    for a, b in combinations_with_replacement(product(range(4), repeat=3), 2):
        sums = [x + y for x, y in zip(a, b)]
        moments = [[x * u + y * v for u, v in zip(a, b)] for x, y in zip(a, b)]
        pairs += 1
        for p, s in enumerate(sums):
            delta = 2 * moments[p][p] - s * s
            if delta == 0:
                assert s % 2 == 0 and s // 2 == a[p] == b[p]
                continue
            root = isqrt(delta)
            assert root * root == delta
            first = []
            for i, x in enumerate(sums):
                diff, rem = divmod(2 * moments[i][p] - x * s, root)
                assert rem == 0 and (x + diff) % 2 == 0
                first.append((x + diff) // 2)
            second = tuple(x - y for x, y in zip(sums, first))
            assert first[p] > second[p] and sorted((tuple(first), second)) == [a, b]
            pivots += 1
        if a == b:
            assert tuple(s // 2 for s in sums) == a
            equal += 1
    print(reads, "spaced reads,", pairs, "word pairs,", pivots, "pivots,", equal, "equal")


def feasible(e, ranges, resets, top, base):
    """Test intervals between simultaneous resets, including empty ones."""
    if abs(top) > 50:
        return False
    start, incoming = 0, 0
    for end in [*resets, len(e)]:
        required = top
        if end < len(e):
            assert ranges[end] == (0, 0)
            required = (e[end] + base // 2) % base - base // 2
        reachable = {incoming}
        for j in range(start, end):
            lo, hi = ranges[j]
            reachable = {f for c in reachable
                         for f in range((lo - e[j] + c + base - 1) // base,
                                        (hi - e[j] + c) // base + 1)
                         if abs(f) <= 50}
        if required not in reachable:
            return False
        if end < len(e):
            start, incoming = end + 1, (required - e[end]) // base
            if abs(incoming) > 50:
                return False
    return True


def check_carries():
    base, rng = 128, Random(1620)
    # Empty intervals at the start, between adjacent resets, and at the end.
    for e, top, expected in [((-128, 129), -1, True), ((-127, 129), -1, False),
                             ((-128, 130), -1, False), ((-128, 129), 0, False),
                             ((0, 0), 51, False)]:
        assert feasible(e, [(0, 0)] * 2, [0, 1], top, base) == expected

    total = accepted = 0
    for n in range(1, 7):
        for mask in range(1 << n):
            resets = [j for j in range(n) if mask >> j & 1]
            for test in range(60):
                ranges, e, carry = [], [], 0
                for j in range(n):
                    lo = rng.randint(-2 * base, 2 * base)
                    hi = lo + rng.randrange(4)
                    if j in resets:
                        lo = hi = 0
                    ranges.append((lo, hi))
                    out = rng.randint(-2, 2)
                    e.append(rng.randint(lo, hi) + carry - base * out)
                    carry = out
                if test % 3 == 1:
                    e[rng.randrange(n)] += rng.choice([-129, -128, -1, 1, 128, 129])
                if test % 3 == 2:
                    carry += rng.choice([-1, 1])
                # Direct integer enumeration, independent of the carry algorithm.
                values = {0}
                for lo, hi in reversed(ranges):
                    values = {base * x + y for x in values for y in range(lo, hi + 1)}
                target = sum(y * base**j for j, y in enumerate(e)) + carry * base**n
                ok = target in values
                assert feasible(e, ranges, resets, carry, base) == ok
                accepted += ok
                total += 1
    print(total, "signed carry comparisons,", accepted, "accepted,", total - accepted,
          "rejected, 5 boundary checks")


def value(z, a, digits):
    return z + a * H + M * sum(d * Q**j for j, d in enumerate(digits))


def terms(z, a, columns):
    return [value(x, t, ds) for x, t, ds in zip(z, a, zip(*columns), strict=True)]


def allocate(total, count, lo, hi):
    assert count * lo <= total <= count * hi
    tops = []
    for left in reversed(range(count)):
        tops.append(min(hi, total - left * lo))
        total -= tops[-1]
    return tops


def pair_outcomes(n, z, a, q, four):
    # Compare each corrected target against a direct integer difference.
    # Changing the candidate top also exercises a nonzero final carry.
    c = 17
    row = value(z, a, q)
    gap = value(n, 100000, [Q // 2] * L)
    target = gap - row if four else row - c
    zp = target % M
    ap, low = divmod((target - zp) // M, Q**L)
    # Keep all three candidate tops within the two-slot range even when
    # the target is negative or too large for any bounded pair.
    ap = min(69999, max(2001, ap))
    digits = [(low // Q**j) % Q for j in range(L)]
    for shift in (-1, 0, 1):
        if four:
            top = 100000 - a - (ap + shift)
            e = [Q // 2 - d for d in q]
            e[0] += (n - z - zp) // M
        else:
            top = a - (ap + shift)
            e = list(q)
            e[0] += (z - c - zp) // M
        assert value(zp, ap + shift + top, e) == target
        ranges = [(d, d) for d in digits]
        exact = value(zp, ap + shift, digits) == target
        assert feasible(e, ranges, [], top, Q) == exact
        yield exact


def check_classes():
    rng = Random(1620)
    count, trials = 0, 1000
    pair_tests = {3: [], 4: []}
    for test in range(trials):
        n = rng.randrange(M)
        gap = value(n, 100000, [Q // 2] * L)
        assert 100000 * H <= gap < 100002 * H
        for small, y in [(True, Z), (True, 20000 * H), (False, 20000 * H),
                         (False, 50000 * H + rng.randrange(H)), (False, gap),
                         (False, 120000 * H), (True, 120000 * H),
                         (True, (1 << 40) * H + test)]:
            lo = R + 1 if small else 0
            z = [lo + rng.randrange(M) for _ in range(3)]
            z.append(lo + (y - sum(z) - lo) % M)
            top, low = divmod((y - sum(z)) // M, Q**L)
            if small and y >= 120000 * H:
                assert top >= 110000
                a = [top, 0, 0, 0]
            else:
                a = allocate(top, 4, 0 if small else 1000, 5500 if small else 31000)
            q = [(low // Q**j) % Q for j in range(L)]
            slots = [[0 if small else rng.randrange(Q // 100 + 1) for _ in z] for _ in q]
            for j, row in enumerate(slots):
                row[rng.randrange(4)] += q[j] - sum(row)
            assert y == sum(terms(z, a, slots))
            if not small:
                pair_tests[4].extend(pair_outcomes(n, sum(z), sum(a), q, four=True))
            count += 1

        # Mix three inputs to a short row. At pinned positions the inputs agree.
        aa = [rng.randrange(1000, 31001) for _ in range(2)]
        if test == 0:
            aa = [31000, 31000]
        elif test % 5 == 1:
            aa = [0, 0]  # repeated old singleton
        elif test % 5 == 2:
            aa[0] = 0  # one old singleton
        zz = [rng.randrange(M) if t else Z for t in aa]
        z = [rng.randrange(M), rng.randrange(M)]
        z.append((n - B - sum(zz) - sum(z)) % M)
        correction, rem = divmod(n - B - sum(zz) - sum(z), M)
        assert rem == 0 and abs(correction) < Q // 100
        a = allocate(100000 - sum(aa), 3, 1000, 35000)
        slots, anchors, q = [], [], []
        for j in range(L):
            free = rng.randrange(3)
            flags = [t and rng.randrange(2) for t in aa]
            sources = [[flag * rng.randrange(Q) for flag in flags] for _ in range(3)]
            if rng.randrange(2):
                sources = [sources[0]] * 3
            offset = Q // 2 + (correction if j == 0 else 0)
            display = [rng.randrange(Q // 100 + 1) for _ in range(3)]
            display[free] = 0
            # Take slot i from input i. Only the free slot can vary.
            mixed = [offset - sum(src) - sum(display) if i == free else display[i]
                     for i, src in enumerate(sources)]
            slots.append(mixed)
            anchors.append(sources[free])
            q.append(sum(mixed))
            assert q[j] == offset - sum(anchors[-1])
        short = terms(z, a, slots)
        assert all(R < w < 35010 * H for w in short)
        assert gap - B - sum(short) == sum(terms(zz, aa, anchors))
        pair_tests[3].extend(pair_outcomes(n, sum(z), sum(a), q, four=False))
    assert 4 * 5502 + 2 * 35010 < 100000 and 3 * 35010 < 110000
    print(count, "ordinary reconstructions,", trials, "mixed anchored rows")
    for width, results in pair_tests.items():
        assert 0 < sum(results) < len(results)
        print(len(results), f"{width}-slot pair tests,", sum(results), "accepted")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    check_marks_and_defects()
    check_guards()
    check_resets()
    check_words()
    check_carries()
    check_classes()
