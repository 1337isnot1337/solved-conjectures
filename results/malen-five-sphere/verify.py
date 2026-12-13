"""Exact checks of the tangent geometry and endpoint colouring in proof.md.

Coordinates (a,x,y) represent a*p + rho*(x*e1 + y*e2) in an orthonormal
frame, with rho^2 = 3/4. All calculations in this file are rational.
The argument for measurable sets is in the written proof.
"""

from fractions import Fraction as Q
from itertools import combinations, product


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


b = -Q(1, 2)
rho2 = 1 - b*b
p = (1, 0, 0)


def dot(x, y):
    return x[0]*y[0] + rho2*(x[1]*y[1] + x[2]*y[2])


def scale(c, v):
    return tuple(c*a for a in v)


def add(x, y):
    return tuple(a+b1 for a, b1 in zip(x, y))


def circle(t):
    return ((1-t*t)/(1+t*t), 2*t/(1+t*t))


directions = {circle(Q(i, j)) for j in range(1, 6) for i in range(-9, 10)}
directions.add((Q(-1), Q(0)))


def geometry():
    require(b*b - rho2 == b, "tangency")
    require(2 * Q(1, 3) * (1 - b) == 1, "original radius")
    count = 0
    for c, s in directions:
        x = (b, c, s)
        y = (b, -c, -s)
        require(dot(x, x) == 1 and dot(x, y) == b, "opposite step")
        # First derivative for moving the pole towards e1, divided by rho.
        velocity = (-c, b/rho2, 0)
        curvature = (0, c, s)  # angular second derivative at the antipode
        require(dot(x, velocity) == 0, "tangency of velocity")
        require(dot(y, velocity) == -2*b*c, "linear coefficient")
        require(dot(x, curvature) == rho2, "quadratic coefficient")
    for (c, s), (u, v) in combinations(sorted(directions), 2):
        det = c*v - s*u
        if not det:
            continue
        x, y = (b, c, s), (b, u, v)
        factor = 2*b/(1 + dot(x, y))
        other = add(scale(factor, add(x, y)), scale(-1, p))
        require(other != p and dot(other, other) == 1, "second intersection")
        require(dot(other, x) == dot(other, y) == b, "two equations")
        first = dot(other, (0, -s, c))
        second = dot(other, (0, -v, u))
        require(first == -second == factor*rho2*det != 0, "opposite signs")
        count += 1
    return count


def sector(c, s):
    if c > 0 and s >= 0:
        return 1
    if s > 0 and c <= 0:
        return 2
    if c < 0 and s <= 0:
        return 3
    return 4


def boundaries():
    # Only height 1/2, opposite longitudes and the south pole can
    # participate in equality in the elementary upper bound.
    south = (-1, 0, 0)
    labels = {south: 1}
    for c, s in directions:
        k = sector(c, s)
        labels[(-b, c, s)] = 0 if k == 1 else k
    conflicts = 0
    for x, y in combinations(labels, 2):
        if dot(x, y) == b:
            require(labels[x] != labels[y], (x, y))
            conflicts += 1
    require(conflicts >= len(directions), "south pole missing")
    for x, y in product(directions, repeat=2):
        if sector(*x) == sector(*y):
            require(x[0]*y[0] + x[1]*y[1] >= 0, (x, y))
    return conflicts


if __name__ == "__main__":
    print(f"Checked {len(directions)} angular samples, {geometry()} transverse "
          f"pairs and {boundaries()} boundary chords.")
