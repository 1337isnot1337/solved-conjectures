"""Exact checks on examples from the finite and quantitative proofs."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def require(condition):
    if not condition:
        raise ArithmeticError("check failed")


def check_signs():
    count = 0
    for k in range(1, 14, 2):
        b = (k + 1) // 2
        family = [frozenset(a) for a in combinations(range(k), b)]
        family_set = set(family)
        counts = [0] * k
        for a in family:
            for i in a:
                other = (frozenset(range(k)) - a) | {i}
                require(other in family_set)
                require((frozenset(range(k)) - other) | {i} == a)
                # Identity of every coefficient, without sampling real lengths.
                for j in range(k):
                    require((2 * (j in a) - 1) + (2 * (j in other) - 1)
                            == 2 * (i == j))
                counts[i] += 1
        require(counts == [comb(k - 1, b - 1)] * k)
        count += sum(counts)
    return count


# Basis 1, i, sqrt(3), i sqrt(3). Products use i^2 = -1 and sqrt(3)^2 = 3.
def multiply(x, y):
    result = [0] * 4
    for a, u in enumerate(x):
        for b, v in enumerate(y):
            result[a ^ b] += u * v * (-1 if a & b & 1 else 1) * (3 if a & b & 2 else 1)
    return tuple(result)


def conjugate(x):
    return (x[0], -x[1], x[2], -x[3])


def minus(x, y):
    return tuple(a - b for a, b in zip(x, y))


def scale(t, x):
    return tuple(t * a for a in x)


def norm2(x):
    return multiply(x, conjugate(x))


def det(cols):
    if not cols:
        return 1
    return sum((-1) ** j * col[0] *
               det([v[1:] for v in cols[:j] + cols[j+1:]])
               for j, col in enumerate(cols))


def check_rotations():
    basis = [tuple(int(i == j) for j in range(4)) for i in range(4)]
    one, unit_i, root, _ = basis
    rotations = [one, unit_i, scale(-1, one), scale(-1, unit_i)]
    # With m = 2, 2 c_h is either 2 or sqrt(3).
    double = scale(2, one)
    diff = multiply(unit_i, minus(double, root))
    determinants = []
    for lam in (double, diff, scale(-1, diff)):
        for u, v in combinations(rotations, 2):
            z = multiply(lam, minus(u, v))
            determinant = det([multiply(z, e) for e in basis])
            require(determinant != 0)
            determinants.append(abs(determinant))

    tests = 0
    for x in product(range(1, 4), repeat=4):
        for u, p, pp in product(rotations, range(2), range(2)):
            ux = multiply(u, x)
            left = multiply(double, ux)
            right = multiply(multiply(unit_i, double if p == pp else root), ux)
            mixed = multiply(left, conjugate(right))
            require(mixed[0] == mixed[2] == 0)
            require(norm2(left) == scale(4, norm2(x)))
            require(norm2(right) == scale(4 - (p - pp)**2, norm2(x)))
            tests += 1
    return sorted(set(determinants)), tests


def check_bounds():
    for m in range(2, 65):
        counts = [0] * m
        for p, pp in product(range(m), repeat=2):
            counts[abs(p - pp)] += 1
        require(max(counts) <= 2 * m)
        require(sum(v*v for v in counts) <= 2*m**3)
    # Uniform bounds after multiplying the finite error by q and using sqrt(2) < 3/2.
    require(2 * (F(1, 10000) + F(3, 200) + F(4, 100)) < F(1, 2))
    require(F(2**48, 2**96-1) + 1 + F(9 * 2**6, 2**12-1) < F(6, 5))
    require(F(2, 100) + F(12, 5) <= F(5, 2))


if __name__ == "__main__":
    print("Sign incidences:", check_signs())
    values, tests = check_rotations()
    print("Nonzero absolute determinants:", values)
    print("Projected shifts:", tests)
    check_bounds()
    print("Height counts and numerical inequalities passed.")
