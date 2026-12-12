"""Exact checks for the middle intervals of SLOPE.md."""

from fractions import Fraction as F

# Endpoints in thousandths. A tuple (p,u,v,w) has probability p/1000
# and uses normalized means u,v/1000,w.
TABLE = [
    (940, 1040, [(265, 2, 675, 7), (735, 1, 1000, 7)]),
    (1040, 1400, [(314, 1, 1000, 5), (154, 2, 1000, 5), (532, 2, 1000, 6)]),
    (1400, 1550, [(197, 1, 1000, 5), (803, 2, 1000, 5)]),
    (1550, 1640, [(202, 1, 1060, 5), (798, 2, 1060, 5)]),
    (1640, 1730, [(308, 1, 2000, 5), (692, 2, 2000, 5)]),
    (1730, 1865, [(217, 1, 2000, 5), (783, 2, 2000, 5)]),
    (1865, 2000, [(113, 1, 2000, 5), (887, 2, 2000, 5)]),
    (2000, 2500, [(24, 2, 2000, 5), (976, 2, 2000, 6)]),
    (2500, 3100, [(579, 2, 2000, 7), (421, 3, 2000, 7)]),
    (3100, 4000, [(174, 2, 3000, 7), (826, 3, 3000, 7)]),
]
K = F(17157, 100000)
R = 1 - K
MU = F(71, 200)
NU = (1 - MU) / 2


def require(ok):
    if not ok:
        raise ArithmeticError('certificate failed')


def g(x):
    t = x % 1
    return x - t * (1 - t)


def check(lo, hi, row):
    mid = (lo + hi) / 2
    data = [(F(p, 1000), F(u), F(v, 1000), F(w)) for p, u, v, w in row]
    require(sum(p for p, *_ in data) == 1)
    points = {F(0), F(1)}
    for p, u, v, w in data:
        require(min(p, u, v, w) > 0 and v >= 2*NU*hi and MU*u + NU*v <= lo)
        for h in (u, v, w):
            points.update(F(i)/h for i in range(1, int(h)+1))
    points = sorted(points)
    for a in (lo, hi):
        terms = []
        delta = K * (2/mid - a/mid**2)
        loss = 0
        for p, u, v, w in data:
            e = a - MU*u - NU*v
            terms += [(p*MU/u, u), (p*NU/v, v), (p*e/w**2, w)]
            delta -= 2*p*e/w**2
            loss += p*MU*R/u
        h1 = sum(b*g(h) for b, h in terms)
        require(h1 + delta > R and K*h1 + delta > loss)
        for l, r in zip(points, points[1:]):
            # K*h1 + delta + H(y) - R*y on [l,r].
            quad, linear, const = 0, -R, K*h1 + delta
            for b, h in terms:
                n = int(h * (l+r)/2)
                quad += b*h*h
                linear -= 2*b*n*h
                const += b*n*(n+1)
            y = max(l, min(r, -linear/(2*quad)))
            require(quad*y*y + linear*y + const > 0)
    return 2*(len(points)-1)


if __name__ == '__main__':
    require((3-K)**2 > 8)
    last = 940
    pieces = 0
    for low, high, row in TABLE:
        require(last == low < high)
        pieces += check(F(low, 1000), F(high, 1000), row)
        last = high
    require(last == 4000)
    print(len(TABLE), 'intervals and', pieces, 'endpoint quadratics verified')
