"""Exact enclosure of two sides of Ma's auxiliary inequality (21) at p=8/7."""
from fractions import Fraction as F


def check(condition):
    if not condition:
        raise ArithmeticError("failed certificate condition")


def cube_root(a):
    check(0 <= a <= 1)
    lo, hi = F(0), F(1)
    for _ in range(48):
        mid = (lo + hi) / 2
        if mid**3 < a:
            lo = mid
        else:
            hi = mid
    check(lo**3 <= a <= hi**3)
    return lo, hi


U, v, t, h = F(14, 15), F(13, 10), F(309, 500), F(15, 16)
r, b, N, T, u = U**6, U**4, U**8, U**7, t * v
check(T < t < U and u*v > 1 and 1 - u*h*U**3 > 0 and 1 - h*b*v > 0)
w = 1 / (1 + h*h)
x = w * (1 - h*b*v)**2 / (1 + N*v*v)
y = w * (v + h*b)**2 / (v*v + N)
m1 = (1 + N*v*v) / (1 + v*v)
m2 = (v*v + N) / (1 + v*v)
lam = r * (1 - t*U) / (1 - t*T) * (t*v*v + U) / (t*v*v + T)
check(0 < lam < 1 and 0 < x < 1 and 0 < y < 1)
check(m1*x + m2*y == w + (1 - w)*N)
z = w + (1 - w)*r
cx, cy, cz = map(cube_root, (x, y + lam*(1 - y), z))
left = [m1*x*(1 - cx[i]) + m2*y*(1 - cy[i]) for i in (1, 0)]
right = [w + (1 - w)*N - z*cz[i] for i in (1, 0)]
scale = 10**6
check(7158 < scale*left[0] <= scale*left[1] < 7159)
check(7201 < scale*right[0] <= scale*right[1] < 7202)
print("Verified 7158 < 10^6 L < 7159 < 7201 < 10^6 R < 7202.")
