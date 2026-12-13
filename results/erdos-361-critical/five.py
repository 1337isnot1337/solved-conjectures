"""Finite parts of FIVE.md. Run with Python 3 and assertions enabled."""

from fractions import Fraction as F
from math import ceil

from gaps import cover, phi, support

X = F(21, 4)
L, H = F(7, 24), F(7, 16)


def other(z):
    return max(phi(X-4, z)/8, phi(X-5, z)/16)


def upper(z):
    return max(phi(X, z), other(z)) if z > 0 else F(0)


def supports():
    # The order-11 two-letter words, scaled to make one letter 1.
    for v in range(2, 11):
        words = {(k+i*(v-1)) % 11 for k in (5, 6, 7) for i in range(k+1)}
        assert set(range(11))-words == {2: {4}, 6: {2}}.get(v, set())

    cases = set()
    for s in range(1, 6):
        for d in range(5*s+2, 4*(s+2)):
            if 420 % d:
                assert d >= 4*(s+1)
                assert d <= 5*(s+1) or (d, s) == (11, 1)
                if s > 1:
                    cases.update((d, c, t) for c, t in support(5, 5, s+1, d))
    expected = {
        (13, (1, 2)): (11, 12), (13, (1, 12)): (6, 7),
        (17, (1, 2, 3)): (16,), (17, (1, 2, 16)): (11,),
        (18, (1, 2, 17)): (12,), (18, (1, 7, 13)): (6, 12),
        (19, (1, 2, 3)): (16, 17, 18), (19, (1, 2, 18)): (11, 12, 13),
        (22, (1, 2, 3, 21)): (16,), (22, (1, 6, 11, 17)): (16,),
        (22, (1, 10, 11, 21)): (16,),
        (23, (1, 2, 3, 4)): (21, 22), (23, (1, 2, 3, 22)): (16, 17),
        (23, (1, 2, 21, 22)): (11, 12),
        (27, (1, 2, 3, 4, 26)): (21,)
    }
    assert cases == {(d, c, t) for (d, c), ts in expected.items() for t in ts}

    # Enlarging the crossing cutoff. Try the extra letter v.
    for j, alpha, first in [(9, F(5, 8), 2), (10, F(5, 8), 3),
                            (12, F(1, 2), 3)]:
        for v in range(first, 11 if j < 12 else 13):
            count, rem = (2, 0) if v > j else divmod(j, v)
            assert (v*count+rem-j) % (11 if j < 12 else 13) == 0
            assert count*F(21, 20)+rem*alpha+F(1, 4) < X
    return len(cases)


def small_orders():
    for d in range(16, 30):
        if 420 % d == 0:
            continue
        m = d//4
        for h in range(2, d):
            if d % h or 420 % (d//h) == 0:
                continue
            assert (d, h) == (22, 2) or m % h == 0
            assert h*((d//h)//4) >= m or (d, h) == (22, 2)
            assert m//h < (3 if d//h <= 9 else 4)
        delta = F(m+1, 2)-F(d, 8)
        assert 0 < delta <= F(1, 2)
        for holes in (0, delta):
            assert 10*(m-F(d, 8)-holes)/m + 2*holes <= X


def mixed():
    # Beyond 25 use floor(D/4) > D/4 - 1.
    assert F(1, 4)-F(1, 26) >= F(4, 19)
    for d in range(13, 26):
        assert 420 % d == 0 or F(d//4, d) >= F(4, 19)
    count = 0
    for j, l, beta, y in [
        (3, 3, F(11, 130), F(3, 4)),
        (4, 2, F(2, 25), F(13, 20)),
        (3, 4, F(2, 25), F(13, 20)),
        (2, 6, F(13, 160), F(61, 100)),
        (4, 3, F(1, 16), F(9, 16))
    ]:
        assert max(phi(X, y)/2, other(y)) <= y*beta
        slope = 2*beta-F(1, 31)
        assert F(1, 4)-F(2, 62) >= F(4, 19)
        assert j*F(4, 19)+l*slope > 1
        for d in range(8, 62):
            if 420 % d == 0:
                continue
            p = max(2 if d < 11 else 3, d//4 if d <= 29 else d//8)
            q = max(1, int(beta*d))
            while q <= 2 and y*(1+F(q, 2)-d*beta) <= F(1, 8):
                q += 1
            # Replace one summand by a paired sum before reducing.
            if d < 13:
                assert (j-1)*p+l*q+1+d//4 > d
            if d < 31:
                assert j*p+(l-1)*q+1+int(2*d*beta) > d
            p = max(p, min(d//4-1, ceil(F(4*d, 19))))
            q = max(q, min(int(2*d*beta)-1, ceil(d*slope)))
            assert j*p+l*q+2 > d, (j, l, d, p, q)
            count += 1
    return count

def windows():
    start = F(11, 28)
    for lo, hi, beta, extra in [
        (L, F(7, 20), F(11, 130), False),
        (F(7, 20), F(3, 8), F(2, 25), False),
        (F(3, 8), start, F(2, 25), True),
        (start, H, F(13, 160), True),
        (H, F(1, 2), F(1, 16), True),
    ]:
        for b in (lo, hi):
            w = ((F(5, 8)-b-upper(1-2*b))/4 if extra
                 else F(1, 8)-b/5)
            assert w >= beta*(1-b)

    p = upper(L)
    assert p < F(1, 64)
    for lo, hi, rows, r, s, v, u in [
        (L, F(1, 3), [(3, 3, 1)], F(1, 3), 0, F(2, 3), F(1, 3)),
        (F(1, 3), F(11, 32), [(3, 3, 1)], F(1, 3), 2*p/3, 0, 0),
        (F(11, 32), F(7, 20), [(3, 3, 2)], F(1, 3), 0, F(1, 3), 0),
        (F(7, 20), F(3, 8), [(4, 2, 0), (3, 4, 0)], F(3, 10), 0, 1, 0),
        (F(3, 8), start, [(5, 1, 0), (3, 4, 0)], F(5, 17), 0, 1, 0),
        (start, F(21, 50), [(5, 1, 0), (2, 6, 0)], F(2, 7), 0, 1, 0),
    ]:
        for j, l, h in rows:
            assert j+l+h-X <= (1+l+2*h)*lo
        for b in (lo, hi):
            assert r*b+s+v*upper(1-2*b)+u*upper(1-3*b) <= F(1, 8)

    # First possible point after 21/50.
    for b in (F(21, 50), H):
        assert 9-9*b <= X and 6-2*b <= X
        assert H/3 <= L/2 and 1-2*b < L
        assert 2*b/7+F(6, 7)*(L/2-b/3) == F(1, 8)

    # Completion with and without the band at H.
    h = F(5, 8)-4*p
    assert h-L > F(1, 4)
    assert F(1, 8)-L/5 > (1+L-2*(h-L)-h)/4
    assert max(phi(X, 1-H)/2, other(1-H)) < F(1, 24)
    assert 8-13*H/2 <= X
    for a in (H, X/11):
        assert a+F(6, 5)*(X/11-a) < F(1, 2)


if __name__ == "__main__":
    small_orders()
    windows()
    rectangles = (cover(5, 7, F(5), F(36, 7), F(1, 4), F(1, 2))
                  + cover(5, 7, F(36, 7), F(6), F(1, 4), F(1, 2)))
    print(f"{rectangles} rectangles, {supports()} support cases,"
          f" {mixed()} mixed bounds. All checks passed.")
