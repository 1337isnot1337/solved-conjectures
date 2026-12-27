"""Exact rational certificates for the weighted deletion inequalities."""
from fractions import Fraction as F

HALF = F(1, 2)


def lower_log(y):
    """A rational lower bound for log y from the odd-power expansion."""
    assert y > 0
    v = (y - 1) / (y + 1)
    return (2 * (v + v**3 / 3 + v**5 / 5 + v**7 / 7)
            - 2 * max(-v, 0)**9 / (9 * (1 - v*v)))


def one_order(r, a, b, w, z, limit=16):
    assert 0 <= a <= b <= F(1, 10) and a * (r + 2) <= 1
    assert 0 < w <= 1 and z >= 0 and r*z < 1+w
    s = r - 1
    p = HALF / (1 + 2*a - (1-2*a)/r)
    leaves = [0, 0]

    def cover(circle, t, T, q, Q, depth):
        # The box has t_i in [t,T] and the sum of squares in [q,Q].
        # Any violation of the proposed bound needs x in [start, 1/2).
        scale = 1 if circle else w
        start = (1+w+z*(q-r*T))/(r*scale)
        if t*t > Q or start >= HALF:
            return
        c = max(p, t) if circle else 0

        def mass(x):
            return 2+(1-2*x)*t+c*(1-x)

        def interval(left, right):
            pair = (left, right)
            if all(lower_log(x) >= 1+a*(1-t)**2-a*t-(1-a)*mass(x)
                   for x in pair):
                return True
            nu = max(HALF, (r-mass(left))/s)
            assert 2*b < nu <= 1
            g = (b/2-a*nu*(1-a))/(nu*(nu/2-b))
            assert g + 1/nu >= 0
            for choice in (0, 1):
                def holds(x):
                    u = mass(x)
                    if g >= 0:
                        h = (Q-t*t, r-u)[choice]
                    else:
                        h = (0, q-u+t*(1-T))[choice]
                    bound = (r-u)/nu-s+a*(r+Q-2*t)-b*s+g*h
                    return lower_log(x/nu**s) >= bound
                if all(holds(x) for x in pair):
                    return True
            return False

        mid = (start + HALF)/2
        if interval(start, HALF) or (interval(start, mid) and interval(mid, HALF)):
            leaves[int(circle)] += 1
            return
        if depth == limit:
            raise ArithmeticError((r, circle, t, T, q, Q, start))
        if depth % 2:
            m = (q+Q)/2
            cover(circle, t, T, q, m, depth+1)
            cover(circle, t, T, m, Q, depth+1)
        else:
            m = (t+T)/2
            cover(circle, t, m, q, Q, depth+1)
            cover(circle, m, T, q, Q, depth+1)

    for circle in (False, True):
        cover(circle, F(0), F(1), F(0), F(r), 0)
    print(r, leaves, flush=True)


# Order, 1000*a, 10000*w, 10000*z. The previous a supplies b.
ROWS = (
    (5, 75, 5389, 982),
    (6, 75, 5846, 1286),
    (7, 75, 5954, 1564),
    (8, 55, 6084, 1056),
    (9, 30, 5981, 893),
    (10, 0, 5726, 978),
)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the checks are enabled.")
    b = F(75, 1000)
    for expected, (r, aa, ww, zz) in enumerate(ROWS, start=5):
        assert r == expected
        a = F(aa, 1000)
        one_order(r, a, b, F(ww, 10000), F(zz, 10000))
        b = a
    assert len(ROWS) == 6 and b == 0
    assert F(43, 50)**10 < F(2, 9)
    assert 10*F(43, 50) - 9 + F(11, 20)*F(7, 9) == F(1, 36)


if __name__ == "__main__":
    main()
