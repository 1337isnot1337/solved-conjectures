"""Exact checks for the perfect-matching and logarithmic-girth construction."""

from fractions import Fraction as Q
from functools import lru_cache
from math import factorial

import certificate as cert
from certificate import A, B, L, R, W, G, H, require, ceildiv, log_upper

F = cert.F.copy()
F[2] -= 2772
F[3] += 5544
F[4] -= 2772


@lru_cache(None)
def psi(x):
    return R if x == 1 else (R * (x - (1-x)*log_upper(1/(1-x)))) // 1


def upper(poly, x):
    n, d = x.as_integer_ratio()
    return sum(ceildiv(R*v*n**j, W*d**j) for j, v in poly.items())


@lru_cache(None)
def inner(x):
    return 100*upper(F, x) - A*psi(x)


@lru_cache(None)
def corner(u, v):
    x, y = 1-u*u, 1-v*v
    return inner(x) + 100*upper(G, (A*x+B*y)/L) - B*psi(y)


def cover(i=0, j=0, k=0):
    """Cover a square in (sqrt(1-x),sqrt(1-y)) by certified cells."""
    d = 2**k
    us = (Q(i, d), Q(i+1, d))
    if us[0]**2 >= Q(15, 16):
        return 1  # small x proved separately
    vs = (Q(j, d), Q(j+1, d))
    bound = max(corner(u, v) for u in us for v in vs)
    if 8*d*d*bound + 9*L*R <= 0:
        return 1
    require(k < 14)
    return sum(cover(2*i+r, 2*j+s, k+1) for r in range(2) for s in range(2))


def exp_lower(x):
    return sum(Q(x**i, factorial(i)) for i in range(81))


def main():
    require(all(v >= 0 for v in F.values()))
    require(sum(F.values()) == sum(cert.F.values()))
    require(min(G) == 20 and sum(G.values()) < W)
    require(Q(F[2], W) + Q(1, 8**18) <= Q(A, 200))
    require(Q(1, 8**18) <= Q(B, 200))
    require(Q(F[3], W) + Q(sum(F[i] for i in F if i >= 4), 16*W) <= Q(A, 600))
    print("terminal rectangles", cover(), "evaluated corners", corner.cache_info().misses)
    p, c = Q(H, W), Q(1, 25)
    cuts = [Q(1, 2000), Q(1, 500), Q(1, 100), Q(36, 1000)]
    require(p*(1-(1-cuts[0])**1024) >= 41*cuts[0])
    require(exp_lower(41) > 10**17)
    for lo, hi in zip(cuts, cuts[1:]):
        require(p*(1-lo)**1024 <= c-hi-hi*log_upper(c/hi))
    require(p*(1-cuts[-1])**1024 < Q(1, 10**17))
    degree = (Q(100*sum(j*v for j, v in F.items()), W*A)
              + Q(100*sum(j*v for j, v in G.items()), W*L) + 1024*p)
    require(degree < 60 and 192*Q(2, 3)-60 > 41)
    require(exp_lower(8) > 1200 and exp_lower(34) > 5*10**14)
    rho = Q(1, 10**15)
    require(2*2*rho*35 + Q(1, 10**13) < Q(3, 10**13))
    require(2*Q(23, 10**6)**2 / 45**2 > Q(5, 10**13))
    z = cert.online(F=F)
    require(z + Q(23, 10**6) < Q(81689, 10**5)*(1-2*rho))
    print("Cut, degree, entropy and probability bounds passed.")


if __name__ == "__main__":
    main()
