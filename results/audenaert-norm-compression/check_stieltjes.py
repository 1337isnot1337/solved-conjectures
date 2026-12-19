"""Exact checks on the Stieltjes density and the remaining integral."""

from fractions import Fraction as F
from itertools import product


def check(condition):
    if not condition:
        raise ArithmeticError("Stieltjes diagnostic failed")


def density(c, s, a, u, p, w, q):
    # Pairs represent x + i sin(pi b) y. Test the boundary calculation
    # with algebraically independent values for s^b, u^b, w^b.
    j2 = 1 - c * c

    def mul(x, y):
        return (x[0] * y[0] - j2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def div(x, y):
        den = y[0] ** 2 + j2 * y[1] ** 2
        r, t = mul(x, (y[0], -y[1]))
        return r / den, t / den

    S = s / a
    H, G = (u - 1) / (u / p - 1), (w - 1) / (w / q - 1)
    D = (1 + s) / (1 + 2 * c * S + S * S)
    x, y = div((1 + s, F(0)), (1 + c * S, -S))
    check((x, y) == (D * (1 + c * S), D * S))
    du, dw = p * p - 2 * a * c * p + a * a, q * q - 2 * a * c * q + a * a
    m, n = (p - a * c, -a), (q - a * c, -a)
    I = ((u + s) * G - (w + s) * H) / (u - w)
    A = div((I - x, -y), mul((-S * c, S), mul(m, n)))
    X = div((H - x, -y), m)[1]
    Y = div((G - x, -y), n)[1]
    check(X == (a * (H - D) - S * D * p) / du)
    J = H - (p - a * c) * (H - G) / (p - q) - x, a * (H - G) / (p - q) - y
    check(div(J, m)[1] == X)
    B = S * du * dw * (-A[1] - X * Y / y) / (H * G)
    L, M = 1 / H, 1 / G
    check(B == (p * q - a * a) * ((u + s) * L - (w + s) * M) / (u - w)
          + s * (p * L + q * M) - (1 + s) * p * q * L * M
          + a * a * (L + M - 1 / D))
    U, W = (p - 1) / (u - 1), (q - 1) / (w - 1)
    check(p * q * (u * L - w * M - (u - w) * L * M) == -u * w * (U - W))
    check(p * q * (L - M) - (u - w) * U * W == w * W - u * U)
    check(s + a * a * (1 - 1 / D) == s * (1 + a * a - 2 * a * c) / (1 + s))
    for t in [F(1, 5), F(1), F(8)]:
        check((u * w - s * t) * (t - s)
              == t * (u + s) * (w + s) - s * (u + t) * (w + t))


if __name__ == "__main__":
    count = 0
    for args in product((F(-9, 10), F(-1, 5), F(0), F(3, 4)), (F(1, 3), F(2)),
                        (F(1, 4), F(1), F(3)), (F(1, 3), F(7, 2)), (F(1, 2), F(2)),
                        (F(2, 3), F(5)), (F(3, 4), F(3))):
        density(*args)
        count += 1
    print(f"{count} exact Stieltjes density and divided difference checks")
