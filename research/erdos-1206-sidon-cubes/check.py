"""Finite checks of the cubic identities, including common factors and scale gaps."""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt

B = 144
D = isqrt(B**3)
cube = [n**3 for n in range(D + 1)]


def via_sums():
    # The smaller root of either representing pair is at most B.
    table = {}
    for i in range(1, B + 1):
        for j in range(i, D + 1):
            table.setdefault(cube[i] + cube[j], []).append((i, j))
    return {(a, b, c, d) for pairs in table.values()
            for (a, d), (b, c) in combinations(pairs, 2)}


def via_differences():
    table = {}
    for b in range(2, B + 1):
        for a in range(1, b):
            table.setdefault(cube[b] - cube[a], []).append((a, b))
    return {(a, b, c, d) for d in range(2, D + 1) for c in range(1, d)
            for a, b in table.get(cube[d] - cube[c], ()) if b <= c}


def require(condition, witness):
    if not condition:
        raise ValueError(witness)


def check(edge):
    a, b, c, d = edge
    require(0 < a < b <= c < d and b <= B and d*d < b**3, edge)
    require(a**3 + d**3 == b**3 + c**3, edge)
    r = b + c - a - d
    require(3*d*d*r >= (b-a)*(c-a)*c > 0, edge)
    common = gcd(a, b, c, d)
    product_g = product_v = 1
    rows = [(d-c, b-a, d+c, b+a), (d-b, c-a, d+b, c+a), (d+a, c+b, d-a, c-b)]
    for i, (left, right, m, n) in enumerate(rows):
        g = gcd(left, right)
        u, v = left // g, right // g
        delta = v**3 - u**3
        product_g *= g
        product_v *= v
        require(0 < u < v and right - left == r, (edge, i))
        require(gcd(m, n, g) in (common, 2*common), (edge, i))
        require(3*u*m*m - 3*v*n*n == delta*g*g, (edge, i))
        require(gcd(9*u*v, 3*u*delta, 3*v*delta) <= 9, (edge, i))
        if i == 0:
            require(u*d*d <= 3*v*b*b, edge)
        else:
            require((v-u)*d <= 4*v*b, edge)
    require((3*product_g) % r == 0 and product_v <= 36*d*d, edge)

    k, l, m, j = (x.bit_length() - 1 for x in edge)
    require(j - m <= 1, edge)
    if l - k >= 3:
        # A different decreasing sequence of adjacent interval lengths
        # tests the order argument without any floating-point logarithms.
        def endpoint(t):
            return Fraction(1, t + 8)
        require(endpoint(k+1) - endpoint(l) >= endpoint(m) - endpoint(j+1), edge)


if __name__ == "__main__":
    collisions = via_sums()
    other = via_differences()
    require(collisions == other, sorted(collisions ^ other)[:3])
    require((1, 9, 10, 12) in collisions, "missing 1729")
    for edge in collisions:
        check(edge)
    print(f"b <= {B}, d <= {D}  |  {len(collisions)} collisions")
    print(f"primitive  {sum(gcd(*e) == 1 for e in collisions)}")
    print(f"d > b*2   {sum(d > 2*b for a, b, c, d in collisions)}")
    print(f"a < b/8   {sum(8*a < b for a, b, c, d in collisions)}")
    print("Both enumerations agree and all algebraic checks pass.")
