"""Exact finite checks for FOUR.md. Use Python 3.12+ with assertions enabled."""

from fractions import Fraction as F
from math import gcd

from gaps import cover, support

X = F(30, 7)


def pairs():
    # Three copies at orders 8 and 9. Normalize the unit letter to 1.
    for d in (8, 9):
        misses = set()
        for v in range(2, d):
            sums = {(i+j*v) % d for i in range(4) for j in range(4-i)}
            for t in range(gcd(d, 60), d, gcd(d, 60)):
                if t not in sums:
                    misses.add((v, t))
        assert misses == ({(5, 4), (7, 4)} if d == 8 else set())

    # The same argument with four summands when the first nondivisor is 7.
    assert not list(support(4, 4, 4, 14))


def failure_sets(s, d):
    """Generating sets C containing 0 with |C|=s+1 and 4C aperiodic.

    Recurse on the nonzero entries in sorted order. The mask 'twice'
    represents 2C for the current partial support. If 2|2C| > d, even
    this partial support has 4C equal to the group.
    """
    mask = (1 << d) - 1
    units = [i for i in range(1, d) if gcd(i, d) == 1]
    others = [i for i in range(1, d) if gcd(i, d) > 1]

    def rotate(bits, i):
        return ((bits << i) | (bits >> (d-i))) & mask

    def extend(c, bits, twice, remaining, normalized):
        if 2*twice.bit_count() > d:
            return
        if len(c) < s:
            for pos, i in enumerate(remaining[:len(remaining)-(s-len(c))+1]):
                more = bits | (1 << i)
                yield from extend(c+(i,), more, twice | rotate(more, i),
                                  remaining[pos+1:], normalized)
            return
        if gcd(*c, d) > 1:
            return

        # Keep the lexicographically first representative up to a unit.
        multipliers = units
        if normalized:
            multipliers = [pow(i, -1, d) for i in c if i in units]
        if any(tuple(sorted(i*u % d for i in c)) < c for u in multipliers):
            return

        four = 0
        for i in range(d):
            if (twice >> i) & 1:
                four |= rotate(twice, i)
        if any(rotate(four, i) == four for i in range(1, d) if d % i == 0):
            return
        step = gcd(d, 420)
        for t in range(step, d, step):
            if not (four >> t) & 1:
                yield c, t

    # If C contains a unit we may make one of its letters 1.
    yield from extend((1,), 3, 7, list(range(2, d)), True)
    if len(others) >= s:
        yield from extend((), 1, 1, others, False)


def progression(s, d, c, t):
    assert d == 4*s+3 and 4 <= s <= 7
    for sign in (1, -1):
        for p in range(1, s+1):
            interval = set(range(p-s, p+1)) - {0}
            if {i % d for i in interval} != {sign*j % d for j in c}:
                continue
            i = (sign*t) % d - 4*p
            if i == 1 or (i == 2 and p == s):
                # Upper bound on the cost of three p's and a pair adding to p+i.
                delta = F(8-s, 14)
                for holes in (0, delta):
                    u = F(p, 2) + delta - holes
                    cost = 6*u/(p+1) + 2*(u-F(i-1, p+1))/(p+1-i)
                    assert cost + 2*holes <= X, (s, p, i, holes, cost)
                return
    raise AssertionError((s, d, c, t))


def supports():
    small, special = set(), set()
    count = 0
    for s in range(1, 10):
        for d in range(4*s+2, (7*(s+2)+1)//2):
            if 420 % d == 0:
                continue
            assert 2*d >= 7*(s+1)
            assert d <= 4*(s+1) or (s, d) in {(1, 9), (2, 13), (3, 17)}
            if s == 1:
                continue
            for c, t in failure_sets(s, d):
                count += 1
                if d in (13, 17):
                    sums = {0}
                    for _ in range(5):
                        sums = {(i+j) % d for i in sums for j in (0,)+c}
                    if t in sums:
                        continue
                if s <= 3:
                    small.add((d, c, t))
                elif (d, c) == (27, (1, 2, 10, 11, 19, 20)):
                    special.add(t)
                else:
                    progression(s, d, c, t)
    expected = {
        (11, (1, 2)): (9, 10), (11, (1, 10)): (5, 6),
        (13, (1, 2)): (11, 12), (13, (1, 12)): (6, 7),
        (17, (1, 2, 3)): (16,), (17, (1, 2, 16)): (11,),
    }
    assert small == {(d, c, t) for (d, c), ts in expected.items() for t in ts}
    assert special == {9, 18}
    return count


def small_orders():
    for d in range(16, 32):
        if 420 % d == 0:
            continue
        m = 2*d//7
        for h in range(2, d):
            if d % h or 420 % (d//h) == 0:
                continue
            assert d//h in (8, 9, 11, 13)
            assert m//h < {8: 3, 9: 4, 11: 4, 13: 4}[d//h]
            assert m % h == 0 or ((d, h) in ((18, 2), (26, 2), (27, 3))
                                 and m % h == 1)
        delta = F(m+1, 2)-F(d, 7)
        assert 0 < delta <= F(1, 2)
        for holes in (0, delta):
            assert 8*(m-F(d, 7)-holes)/m + 2*holes <= X

    assert F(2, 7)-F(1, 16) >= F(2, 9)
    for d in range(8, 16):
        assert 420 % d == 0 or F(2*d//7, d) >= F(2, 9)
    for d in range(8, 32):
        if 420 % d == 0:
            continue
        assert 3*max(2*d//7, 3 if d == 9 else 0) + 2*(d//6) + 2 > d
        assert d == 9 or 7*(d//5)+2 > d


def late_rows():
    checked = 0
    for lower, upper, scale, rows in [
        (2, F(32, 15), 64, [(6, (1, 2, 5)), (7, (1, 5, 0)), (17, (3, 1, 2))]),
        (F(32, 15), F(208, 97), 39,
         [(2, (0, 6, 1)), (9, (2, 3, 1)), (7, (3, 0, 4))]),
        (F(5, 2), F(14, 5), 14, [(3, (2, 4)), (2, (4, 1))]),
        (F(14, 5), F(23, 8), 23, [(3, (1, 6)), (5, (4, 1))]),
        (F(23, 8), 3, 3, [(1, (3, 3))]),
        (F(208, 97), F(30, 13), 13, [(1, (1, 5, 0)), (4, (3, 2, 0))]),
    ]:
        for a in (F(lower), F(upper)):
            cap = (30-5*a)/4
            thresholds = (7, cap, 7-2*a)
            for weight, row in rows:
                assert weight > 0
                assert sum(i*y for i, y in zip(row, thresholds)) <= 30+a
                if len(row) == 3:
                    assert 2*row[0]+sum(row[1:]) >= 7
                else:
                    assert sum(row) >= 5
                checked += 1
            coefficients = [sum(w*r[i] for w, r in rows)
                            for i in range(len(rows[0][1]))]
            if scale == 13:
                assert coefficients == [13, 13, 0]
                assert 5*a/13+30*F(1, 13)-a <= 1
                assert 5*a/13+cap-a-F(5, 2) <= 1
            else:
                assert all(x == scale for x in coefficients)
                assert sum(w for w, _ in rows)*a <= scale
    return checked


def restore():
    for j, first, hmax, alpha, slope in [
        (10, 3, F(5, 14), F(4, 7), F(3, 5)),
        (12, 4, F(1, 7), F(3, 7), F(2, 3))
    ]:
        for v in range(first, j+1):
            count, rem = divmod(j, v)
            for h in (0, hmax):
                upper = count*F(15, 14)+rem*(alpha-h*slope)+2*h
                assert upper < X or (upper == X and rem > 0)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    pairs()
    small_orders()
    restore()
    rectangles = sum(cover(4, 7, l, r, F(1, 4), F(1, 2))
                     for l, r in [(F(4), F(150, 37)), (F(150, 37), F(5))])
    print(f"{rectangles} rectangles, {supports()} support and target pairs, "
          f"{late_rows()} weighted row endpoints checked")


if __name__ == "__main__":
    main()
