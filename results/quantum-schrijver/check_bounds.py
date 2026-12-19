"""Exact consistency checks for the quantum Schrijver and Bethe bounds.

Standard library only. A Gaussian integer is a pair of ordinary integers.
The determinant routine adapts the subset expansion in the repository's
research/minc/finite-chord/check_stability.py.
"""

from fractions import Fraction as Q
from math import prod


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


zero = (0, 0)
one = (1, 0)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def conj(x):
    return x[0], -x[1]


def scale(c, x):
    return c*x[0], c*x[1]


def mul(x, y):
    return x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0]


def total(xs):
    r = zero
    for x in xs:
        r = add(r, x)
    return r


def eye(n, d):
    return [[(d, 0) if i == j else zero for j in range(n)] for i in range(n)]


def plus(a, b, c=1):
    return [[add(x, scale(c, y)) for x, y in zip(u, v)] for u, v in zip(a, b)]


def adjoint(a):
    return [[conj(x) for x in row] for row in zip(*a)]


def times(a, b):
    return [[total(mul(x, y) for x, y in zip(row, col)) for col in zip(*b)]
            for row in a]


def det(a):
    # Append one row at a time, recording the occupied columns.
    out = {0: one}
    for row in a:
        nxt = {}
        for mask, z in out.items():
            for j, x in enumerate(row):
                if x == zero or mask >> j & 1:
                    continue
                bit = mask | (1 << j)
                sign = (-1)**((mask >> (j+1)).bit_count())
                nxt[bit] = add(nxt.get(bit, zero), scale(sign, mul(z, x)))
        out = nxt
    return out.get((1 << len(a))-1, zero)


def discriminant(mats, den):
    # Inclusion-exclusion extracts the squarefree monomial of total degree n.
    n = len(mats)
    coeff = 0
    for mask in range(1, 1 << n):
        a = eye(n, 0)
        for j in range(n):
            if mask >> j & 1:
                a = plus(a, mats[j])
        d, im = det(a)
        check(im == 0 and d >= 0, ("partial determinant", mask, d, im))
        coeff += (-1)**(n-mask.bit_count()) * d
    return Q(coeff, den**n)


def examples(n, k):
    """Numerators of the tuple and spectra, with common denominator 5n."""
    a = [eye(n, 5) for _ in range(n)]
    spreads = [0] * n
    if n == 3:
        # Three traceless perturbations summing to zero, of norms 3,4,5.
        a[0][0][0], a[0][1][1] = (8, 0), (2, 0)
        a[1][0][1], a[1][1][0] = (0, 4), (0, -4)
        a[2] = plus(plus(eye(n, 15), a[0], -1), a[1], -1)
        spreads = [3, 4, 5]
    else:
        edges = [(0, 1, (k, 0)), (1, 2, (k, 0)), (2, 0, (0, k))]
        for j, (s, t, z) in enumerate(edges[:n//2]):
            for i in (2*j, 2*j+1):
                a[i][s][t] = scale((-1)**i, z)
                a[i][t][s] = conj(a[i][s][t])
                spreads[i] = k
    eig = [[5-x, 5+x] + [5]*(n-2) for x in spreads]
    return a, eig, 5*n


def verify(n, k):
    a, eig, d = examples(n, k)
    identity = eye(n, d)
    summed = eye(n, 0)
    for x, row in zip(a, eig):
        summed = plus(summed, x)
        check(x == adjoint(x), "Hermitian")
        check(sum(row) == d and min(row) >= 0 and max(row) <= d, "spectrum")
        # Equality of characteristic polynomials at more than n points.
        for t in range(n+1):
            check(det(plus(eye(n, t), x, -1)) == (prod(t-s for s in row), 0),
                  ("characteristic polynomial", n, k, row, t))
    check(summed == identity, "sum")
    if n >= 3:
        j = 1 if n == 3 else 2
        check(times(a[0], a[j]) != times(a[j], a[0]), "noncommuting")
    if n >= 6:
        triple = times(times(a[0], a[2]), a[4])
        check(sum(triple[i][i][1] for i in range(n)) != 0, "nonreal trace")

    b = [times(x, plus(identity, x, -1)) for x in a]
    c = [plus(identity, x) for x in a]
    da, db, dc = discriminant(a, d), discriminant(b, d*d), discriminant(c, d)
    spectrum = [s for row in eig for s in row]
    rhs7 = prod(Q(d-s, d) for s in spectrum)
    rhs8_power = prod(Q(d-s, d)**(d-s) for s in spectrum)
    check(db >= rhs7, ("Schrijver", n, k))
    check(da**d >= rhs8_power, ("Bethe", n, k))
    # For C_i = I + A_i and the feasible densities A_i, exponentiate d*f.
    extra = prod(Q(d+s, s)**s for s in spectrum if s)
    check(dc**d >= rhs8_power * extra, ("variational", n, k))
    # At strictly interior spectra the row optimum for B_i is A_i, from
    # h'(p) + log(p(1-p)) = -2 and concavity on the simplex.
    if min(spectrum) > 0 and max(spectrum) < d:
        check(db <= Q(n, n-1)**(n*(n-1)) * rhs7, ("upper estimate", n, k))
    shear = eye(n, 1)
    shear[0][1] = (1, 1)
    transformed = [times(times(shear, x), adjoint(shear)) for x in c]
    check(det(shear) == one and discriminant(transformed, d) == dc, "congruence")
    return min(spectrum) == 0


def counterexample():
    # Encode symmetric matrices [[a, b*sqrt(3)], [b*sqrt(3), c]] by a,b,c.
    def det2(a, b, c):
        return a*c - 3*b*b

    e = Q(1, 256)
    p, r = (1, 0, 0), (Q(3, 4), Q(1, 4), Q(1, 4))
    for x in (p, r):
        check(x[0]+x[2] == 1 and det2(*x) == 0, "rank-one projector")
    delta = [x-y for x, y in zip(r, p)]
    check(delta[0]+delta[2] == 0 and det2(*delta) == -Q(1, 4), "eigenvalues")
    a, b = [[e*i+(1-e)*x for i, x in zip((1, 0, 1), proj)] for proj in (p, r)]
    disc = det2(*(x+y for x, y in zip(a, b))) - det2(*a) - det2(*b)
    check(det2(*a) == e and det2(*b) == e, "determinants")
    proposed = Q(1, 8)
    check(proposed**2 == 4*e and disc > Q(1, 4) > proposed, "upper counterexample")
    print("At epsilon = 1/256, D =", disc, "and 2 exp(M) =", proposed)


def main():
    counterexample()
    total_cases = singular = noncommuting = complex_traces = 0
    for n in range(2, 8):
        for k in ([5] if n == 3 else [1, 3, 5]):
            singular += verify(n, k)
            total_cases += 1
            noncommuting += n >= 3
            complex_traces += n >= 6
    print(total_cases, "tuples passed, including", singular, "singular,",
          noncommuting, "noncommuting and", complex_traces, "with nonreal triple trace")


if __name__ == "__main__":
    main()
