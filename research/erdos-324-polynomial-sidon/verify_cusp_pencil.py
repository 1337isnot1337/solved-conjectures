"""Verify the exact resultant and positivity certificate for the cusp pencil."""
from math import comb

import sympy as sp


a, b, u, t, s, q, x, y = sp.symbols("a b u t s q x y")
beta = a**2 - 1
quadratic = b + 3 * beta * u + 3 * a * u**2
cubic = quadratic + u**3
critical = 3 * sp.diff(quadratic, u) * cubic - 2 * quadratic * sp.diff(cubic, u)
resultant = sp.resultant(critical, quadratic**3 - t * cubic**2, u)
constant, factors = sp.factor_list(resultant)
assert abs(constant) == 729 and (b, 6) in factors and len(factors) == 2
values, multiplicity = next((p, m) for p, m in factors if p != b)
assert multiplicity == 1
values *= constant // 729
assert sp.degree(critical, u) == sp.degree(values, t) == 3

factor_a = 27 - 81*s + 9*(9-q)*s**2 - 4*(7-3*q)*s**3 + (1-q)**2*s**4
factor_b = (
    81*(5-4*q) - 162*(9-7*q)*s + 9*(205-170*q+13*q**2)*s**2
    - 24*(35-34*q+7*q**2)*s**3 + 16*(3-2*q)*(1-q)**2*s**4
)
value_coordinates = {s: a*b/beta**2, q: 1/a**2}
discriminant = sp.discriminant(values, t)
constant, factors = sp.factor_list(discriminant)
expected_a = sp.cancel(beta**6 * factor_a.subs(value_coordinates))
expected_b = sp.cancel(a**2 * beta**6 * factor_b.subs(value_coordinates))
assert constant == 4096 and len(factors) == 2
assert {multiplicity: sp.expand(factor) for factor, multiplicity in factors} == {
    2: sp.expand(expected_a),
    3: sp.expand(expected_b),
}

scaled = sp.Poly(factor_b.subs({s: 3*x/4, q: y/4}), x, y)
certificate = [
    [
        512 * sum(
            scaled.nth(k, ell) * sp.Rational(comb(i, k), comb(4, k))
            * sp.Rational(comb(j, ell), comb(3, ell))
            for k in range(i + 1) for ell in range(j + 1)
        )
        for j in range(4)
    ]
    for i in range(5)
]
assert certificate == [
    [207360, 193536, 179712, 165888],
    [67392, 62640, 57888, 53136],
    [15984, 14184, 12501, 10935],
    [7776, 6480, 5346, 4374],
    [5184, 3888, 2916, 2187],
]
print("Verified the critical-value discriminant and 20 positive coefficients.")
