"""Exact checks for the threshold comparison. Run with Python 3.12 or later."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod


def check(condition, *data):
    if not condition:
        raise ArithmeticError(data)


def thresholds(n, p, r):
    return [
        sum(
            comb(p*t - 1, j) * comb(n - p*t + 1, r - j)
            for j in range(t, r + 1)
        )
        for t in range(1, r + 1)
    ]


def inside(t, b, u):
    return prod(max(t - i, 0) / (t + i*u) for i in range(b))


def outside(s, v, u, a):
    return prod(max(s - i, 0) / (s - a + i*u) for i in range(1, v))


def check_range(p, h):
    u = Q(1, p - 1)
    a = 1 - h*u
    V = (1 + u)**(p - 1)
    W = {(b, v): comb(p, b + v)*u**(b + v)
         for b in range(1, p) for v in range(1, p + 1 - b)}
    A = sum((v - 1)*w for (_, v), w in W.items())
    B = (1 + u)*sum(comb(v, 2)*w for (_, v), w in W.items())
    check(A == V/2 - 1 and B == (1 - u)*V/6, p, h)
    slack = a*(2 - a + u)*(3 - a + u) - 6*(B - a*A)
    check(slack >= 0 and (slack == 0) == ((p, h) == (5, 3)), p, h)
    for s in (1, 2, 3, 6, 23):
        change = sum(w*(outside(s + 1, v, u, a) - outside(s, v, u, a))
                     for (_, v), w in W.items())
        check(s*(s + 1)*change < a, p, h, s)
    for t, s in ((1, 1), (2, 3), (4, 2), (5, 8)):
        n = p*(t + s) - 1 + h
        F = thresholds(n, p, t + s)
        L = comb(p*t - 1, t)*comb(p*(s - 1) + h, s)
        D = sum(w*inside(t, b, u)*outside(s, v, u, a)
                for (b, v), w in W.items()) - 1 + a/s
        check(D*L == (1 - a/s)*(F[t] - F[t - 1]), p, h, s, t)


def main():
    counts = direct = normalized = 0
    for p in range(2, 17):
        for h in range(p + 3):
            if 1 <= h <= min(p - 2, (p + 1)//2):
                check_range(p, h)
                normalized += 1
            for r in range(1, 15):
                n = p*r - 1 + h
                F = thresholds(n, p, r)
                check(F[0] == comb(n, r) - comb(n - p + 1, r), p, h, r)
                check(F[-1] == comb(p*r - 1, r), p, h, r)
                check(max(F) == max(F[0], F[-1]), p, h, r)
                if p == 2 and h == 1:
                    check(len(set(F)) == 1, p, h, r)
                else:
                    check(all(x < max(F) for x in F[1:-1]), p, h, r)
                if 1 <= h <= min(p - 2, (p + 1)//2):
                    D = [Q((F[t] - F[t - 1]) * ((p - 1)*(r - t - 1) + h),
                           (p - 1)*(r - t)*comb(p*t - 1, t)
                           * comb(p*(r - t - 1) + h, r - t))
                         for t in range(1, r)]
                    check(all(x < y for x, y in zip(D, D[1:])), p, h, r)
                counts += 1
                if n <= 13:
                    G = [sum(e[t - 1] < p*t - 1 for e in combinations(range(n), r))
                         for t in range(1, r + 1)]
                    check(F == G, n, r, p)
                    direct += 1
    print(f"{counts} threshold lists, {direct} direct enumerations, "
          f"{normalized} normalized parameter pairs")


if __name__ == "__main__":
    main()
