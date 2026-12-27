"""Exact rational certificates for the weighted deletion inequalities."""
from fractions import Fraction as F

HALF = F(1, 2)


def lower_log(y):
    """A rational lower bound for log y from the odd-power expansion."""
    assert y > 0
    v = (y - 1) / (y + 1)
    return (2 * (v + v**3 / 3 + v**5 / 5 + v**7 / 7)
            - 2 * max(-v, 0)**9 / (9 * (1 - v*v)))


def one_box(r, a, b, w, z, q0, q1, limit=20):
    assert 0 <= a <= b <= F(3, 10)
    assert 0 < w <= 1 and z >= 0 and (r-q0)*z < 1+w
    s = r-1
    cap = HALF
    while lower_log(cap) < 3*a-1:
        cap += F(1, 200)
    assert cap < 1
    leaves = [0, 0]

    def cover(circle, t, T, q, Q, depth):
        scale = 1 if circle else w
        start = (1+w+z*(q-r*T))/(r*scale)
        if t*t > Q or start >= cap:
            return
        if circle:
            W = r + 2*a*Q/(1-2*a)
            d = max(1, a*W)
            H = 1 + 2*a*d - d*d/W
            A = 1 - 1/W
            p = 1/(A+H)
            threshold = 2*H/(3*H-A)

        def mass(x):
            u = 2+(1-2*x)*(t if x<=HALF else T)
            if circle:
                u += t*(1-x)+max(p-t,0)*min(1-x,threshold)
            return u

        def interval(left, right):
            pair = [(x,mass(x)) for x in (left,right)]
            if all(lower_log(x) >= 1+a*(1-t)**2-a*t-(1-a)*u-a*t*x*(u-T)
                   for x,u in pair):
                return True
            v0 = max(2*b+F(1,100), (r-pair[0][1])/s)
            for nu in dict.fromkeys([v0, (1+v0)/2, F(1), min(F(1),v0+F(3,100)),
                                     min(F(1),v0+F(9,100))]):
                vals = [(x,u,lower_log(x/nu**s)-(r-u)/nu+s-a*(r+Q-2*t)) for x,u in pair]
                for bb in dict.fromkeys([b,a,(a+b)/2]):
                    assert 2*bb < nu <= 1 and a <= bb <= b
                    g = (bb/2-a*nu*(1-a))/(nu*(nu/2-bb))
                    assert g + 1/nu >= 0
                    if g >= 0:
                        if (all(value >= g*(Q-t*t)-bb*s for x,u,value in vals)
                                or all(value >= g*(r-u)-bb*s for x,u,value in vals)):
                            return True
                    else:
                        if (all(value >= -bb*s for x,u,value in vals)
                                or all(value >= g*(q-u+t*(1-T)+t*x*(u-T))-bb*s
                                       for x,u,value in vals)):
                            return True
            return False

        mid = (start + cap)/2
        if interval(start, cap) or (interval(start, mid) and interval(mid, cap)):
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
        cover(circle, F(0), F(1), q0, q1, 0)
    return leaves


# Order, 1000*a, then (10000*w, 10000*z) on each sixth of [0,r].
ROWS = [(3, 298, [[5983, 2302], [6053, 2928], [6039, 3331], [6376, 4043], [7215, 5009], [5754, 5683]]),
        (4, 296, [[6589, 2835], [6954, 3750], [7782, 4565], [8167, 4800], [8881, 4966], [9176, 5139]]),
        (5, 261, [[6643, 2310], [6607, 2981], [7700, 3676], [8062, 3993], [8520, 4176], [1971, 6100]]),
        (6, 213, [[6528, 2081], [6855, 2443], [7444, 2813], [7730, 3049], [7890, 3251], [2175, 4865]]),
        (7, 167, [[6251, 1712], [6658, 1979], [7053, 2240], [7225, 2399], [7318, 2579], [2216, 3935]]),
        (8, 125, [[6191, 1480], [6518, 1651], [6714, 1827], [6802, 1929], [5906, 2227], [2106, 3246]]),
        (9, 86, [[6114, 1275], [6286, 1359], [6383, 1489], [6431, 1593], [2919, 2295], [2133, 2765]]),
        (10, 48, [[5965, 1093], [6122, 1132], [6165, 1223], [6194, 1298], [3395, 1834], [2103, 2403]]),
        (11, 8, [[5898, 940], [5994, 1002], [6027, 1098], [6009, 1184], [3342, 1661], [2076, 2054]])]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so all checks are enabled.")
    b = F(3, 10)
    assert len(ROWS) == 9
    for expected, (r, aa, pairs) in enumerate(ROWS, start=3):
        assert r == expected and len(pairs) == 6
        a = F(aa, 1000)
        counts = [0, 0]
        for j, (ww, zz) in enumerate(pairs):
            result = one_box(r, a, b, F(ww, 10000), F(zz, 10000),
                             F(j*r, 6), F((j+1)*r, 6))
            counts = [x+y for x, y in zip(counts, result)]
        print(r, counts, flush=True)
        b = a
    q = F(10, 11)**11
    c = F(109, 500)
    k = F(1741, 2000)
    assert k**11 < c and 11*k-10+F(6, 11)*(1-c) > 0
    assert 2/c+1/q > 12


if __name__ == "__main__":
    main()
