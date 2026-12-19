"""Exact second variations for the 2 by 4 block in block.md."""
from fractions import Fraction as Q
from itertools import combinations


class Jet:
    """x0 + i*t*x1 - t^2*x2 + O(t^3) with real rational x_j."""

    def __init__(self, x0, x1=0, x2=0):
        self.x = x0, x1, x2

    def __add__(self, other):
        if not isinstance(other, Jet):
            other = Jet(other)
        return Jet(*(a + b for a, b in zip(self.x, other.x)))

    __radd__ = __add__

    def __mul__(self, other):
        a, b, c = self.x
        if not isinstance(other, Jet):
            return Jet(a * other, b * other, c * other)
        u, v, w = other.x
        return Jet(a*u, a*v+b*u, a*w+b*v+c*u)

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-other)

    def square_norm(self):
        a, b, c = self.x
        return Jet(a*a, 0, 2*a*c-b*b)


def advance(u, s, t, speed):
    """Starting at s, follow a Koebe slit to t, using lambda=exp(i*speed*x)."""
    lam = Jet(1, speed, Q(speed**2, 2))
    v = [Jet(1)]
    product = [Jet(1)]
    for j in range(1, len(u)):
        high = sum(product[k] * (u[j-2-k]*s**2 - v[j-2-k]*t**2)
                   for k in range(j-1))
        v.append(u[j] + 2*(s-t)*lam*product[j-1] - lam*lam*high)
        product.append(sum(v[k]*u[j-k] for k in range(j+1)))
    return v


def coefficients(pieces, scale):
    u = [Jet(1)] + [Jet(0)]*6
    s = Q(1)
    for j in range(pieces+2, 2, -1):
        t = 1 - Q(1, 2**(j+1))
        if s > t:
            u = advance(u, s, t, 0)
        s = 1 - Q(1, 2**j)
        u = advance(u, t, s, 2**(j+1))
    u = advance(u, s, Q(3, 4), 0)
    return advance(u, Q(3, 4), Q(0), scale)


def evaluate(u):
    # c^2 = u, b*u = 1
    c = [Jet(1)]
    b = [Jet(1)]
    for j in range(1, 7):
        c.append((u[j] - sum(c[i]*c[j-i] for i in range(1, j))) * Q(1, 2))
        b.append(-sum(b[i]*u[j-i] for i in range(j)))
    def entry(i, j):
        return sum(c[i-p]*b[p+q+2]*c[j-q]
                   for p in range(i+1) for q in range(j+1))
    def A(k):
        return sum(z.square_norm() for z in c[:k])
    d, e = [[entry(i, j) for j in range(4)] for i in range(2)]
    tr = sum(z.square_norm() for z in d+e)
    det = sum((d[i]*e[j]-d[j]*e[i]).square_norm()
              for i, j in combinations(range(4), 2))
    weight = A(2)*A(4)*Q(1, 64)
    p = Jet(1) - weight*tr + weight*weight*det
    ma = Jet(64) - (u[2]*u[4]-u[6]).square_norm()
    assert p.x[:2] == ma.x[:2] == (0, 0)
    return -p.x[2], -ma.x[2]


if __name__ == "__main__":
    p, ma = evaluate(coefficients(192, 96))
    assert -1116 < p < -1115
    assert 3894767 < ma < 3894768
    print("Operator determinant second coefficient between -1116 and -1115.")
    print("Ma squared slack second coefficient between 3894767 and 3894768.")
