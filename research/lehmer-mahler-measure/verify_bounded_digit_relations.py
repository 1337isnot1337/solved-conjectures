"""Certify Gaussian-channel margins and bounded-height gcd examples."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import isqrt, log

from sympy import Poly, symbols


def sqrt_bounds(x):
    scale = 10**14
    low = isqrt(x.numerator * scale**2 // x.denominator)
    return F(low, scale), F(low + 1, scale)


def exp_negative_bounds(x):
    # Consecutive odd and even Taylor polynomials enclose exp(-x).
    term = total = F(1)
    for k in range(1, 42):
        term *= -x / k
        total += term
    return total, total + term * (-x / 42)


def ternary_bounds(t):
    u = t*t
    root_low, root_high = sqrt_bounds(1 + u/4)
    f_low = u * exp_negative_bounds(u/8)[0] / (3 * root_high)
    a_low = t * root_low / 2
    a_squared = u * (1 + u/4) / 4
    # sqrt(2 pi) > sqrt(6).
    tail_upper = exp_negative_bounds(a_squared/2)[1] / (a_low * sqrt_bounds(F(6))[0])
    return f_low, (1 - tail_upper) / (1 + exp_negative_bounds(u/2)[1])


def check_constants():
    for t in [F(9, 10), F(3, 2)]:
        u = t*t
        assert u * exp_negative_bounds(u/2)[0] / sqrt_bounds(1 + u)[1] > F(2, 5)
    cuts = [F(9, 4), F(27, 10), F(57, 20), F(25, 8)]
    margins = [(580, 870), (560, 960), (517, 975)]
    for left, right, (fl, gl) in zip(cuts, cuts[1:], margins):
        assert min(ternary_bounds(left)[0], ternary_bounds(right)[0]) > F(fl, 1000)
        assert ternary_bounds(left)[1] > F(gl, 1000)
        assert F(fl*gl, 10**6) > F(504, 1000)
    assert cuts[-1]/cuts[0] == F(25, 18)
    assert F(25, 18)**5 < F(5, 3)**4


def check_reversals():
    x = symbols("x")

    def poly(expr):
        return Poly(expr, x)

    def height(p):
        return max(map(abs, p.all_coeffs()))

    lehmer = poly(x**10 + x**9 - x**7 - x**6 - x**5 - x**4 - x**3 + x + 1)
    assert lehmer.is_irreducible
    for gap in (43, 45, 51):
        companion = poly(1 + x**gap * (1+x**16))
        positive = [(p, k) for p, k in companion.factor_list()[1] if not p.is_cyclotomic]
        assert len(positive) == 1 and positive[0][1] == 1
        coefficients = positive[0][0].all_coeffs()
        assert coefficients != coefficients[::-1] and height(lehmer * companion) == 1
    assert lehmer.eval(F(1177, 1000)) > 0 and lehmer.eval(1) < 0
    assert F(1177, 1000)**2 < F(25, 18)
    u = lehmer * poly(x**13 - 1)
    v = lehmer * poly(x**14 + 1)
    assert u.gcd(v) == lehmer
    inside = v + poly(x**50)*u
    for n in (80, 81, 94):
        f = u + poly(x**n)*inside
        assert height(f) == 1 and abs(f.LC()) == 1 and abs(f.TC()) == 1
        reverse = Poly.from_list(f.all_coeffs()[::-1], x)
        rest = f.gcd(reverse).exquo(lehmer)
        assert all(p.is_cyclotomic for p, _ in rest.factor_list()[1])
    # The starting polynomial includes residual torsion and nontorsion multiplicities.
    d = lehmer * poly(x + 1)
    common = d * lehmer**2 * poly((x + 1)**2 * (x**2+1))
    words = [d*lehmer, d*poly(x+1), d*poly(x**2+1)]
    gap, start, combined = 32, 0, poly(0)
    for j, word in enumerate(words, 1):
        for _ in range(2**j):
            combined += poly(x**(gap*start))*word
            start += 1
    assert common.gcd(combined) == d
    assert height(combined) == max(map(height, words))


def check_conditional_collisions():
    x = symbols("x")
    small = Poly(x**2-x-1, x)
    words = [Poly.from_list(digits, x) for digits in product((-1, 0, 1), repeat=5)]
    for extra in (small, Poly(x+1, x)):
        groups = defaultdict(Counter)
        for word in words:
            value = tuple(word.rem(small).all_coeffs())
            lift = tuple(word.rem(small*extra).all_coeffs())
            groups[value][lift] += 1
        error = F(0)
        conditional_entropy = 0
        for counts in groups.values():
            size = sum(counts.values())
            for count in counts.values():
                error += F(count*(size-count), len(words)*size)
                conditional_entropy += count/len(words)*log(size/count)
        support = sum(map(len, groups.values()))
        assert 0 < error < 1 and conditional_entropy > 0
        assert conditional_entropy <= log(2) + float(error)*log(support)


if __name__ == "__main__":
    check_constants()
    check_reversals()
    check_conditional_collisions()
    print("Verified rational Gaussian bounds, coefficient heights, multiplicities and reversals.")
