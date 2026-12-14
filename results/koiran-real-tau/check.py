"""Exact cross-checks for the root-count note. Run with Python 3 and SymPy."""
from itertools import product
from math import comb, prod

from sympy import Poly, QQ, oo, symbols

x = symbols('x')


def positive_count(expr):
    """Sturm count of distinct roots in (0,infinity), discarding the origin."""
    f = Poly(expr, x, domain=QQ)
    assert not f.is_zero
    if f.eval(0) == 0:
        f = f.exquo(Poly(x**min(m[0] for m in f.monoms()), x, domain=QQ))
    return f.count_roots(0, oo)


def sharp(p):
    left, right = 1, 2
    for j in range(p):
        d = 16**(p-1-j)
        m = 1 if j == 0 else 2 * 16**j
        top, bottom = (1 + x**(2*d))**m, (2*x**d)**m
        if j % 2:
            top, bottom = bottom, top
        left, right = left * top, right * bottom
    return positive_count(left - right)


def unit_binomials():
    """Integer exponent shifts, equal degrees and exact rational sign witnesses."""
    n, M, L = 3, 3, 8
    b = [L*M**(n-i)*(M+1)**i for i in range(n+1)]
    a = [v + (-1)**(n-i)*comb(n, i) for i, v in enumerate(b)]
    assert a == [215, 291, 381, 513] and b == [216, 288, 384, 512]
    assert sum(a) == sum(b) and len(set(a+b)) == 2*(n+1)
    for gaps in (a, b):
        sums = {0}
        for d in gaps:
            sums |= {s+d for s in sums}
        assert len(sums) == 2**(n+1)
    for s, sign in ((6, 1), (7, -1), (8, 1)):
        q = 2**s

        def cleared(gaps):
            return prod(q**d + (q-1)**d for d in gaps)

        assert sign*(cleared(a) - cleared(b)) > 0


def main():
    unit_binomials()
    print("Unit-binomial degree, subset-sum and rational sign checks passed.")
    for p in (1, 2):
        assert sharp(p) == 2*p

    # Chain, unrestricted first jump, large nonintegral second jump.
    cases = 0
    for gaps in ((1, 2, 4, 8), (2, 3, 6, 12), (1, 2, 7, 14)):
        for a, b, c, d in product((1, 3), repeat=4):
            g, h, i, j = gaps
            diff = (x**g + a)**2 * (x**i + c) - 3*x*(x**h+b)*(x**j+d)
            assert positive_count(diff) <= 8
            cases += 1

    # A common positive root, an extra positive pole and a complex pair.
    z = x**2
    f = (z-1)**2 * (z*z+1)*(x+1)**3 - (z-1)*(z-4)*(x+3)
    assert positive_count(f) <= 2*2 + 3*4
    assert f.subs(x, 1) == 0

    # Check the clearing identity with arbitrary signs and both reflections.
    for a in (1, 2):
        for j in range(5):
            lhs = x**(2**j) - a
            for s in range(4-j):
                lhs *= x**(2**(j+s)) + a**(2**s)
            assert Poly(lhs - (x**16 - a**(2**(4-j))), x).is_zero
    for signs in product((-1, 1), repeat=4):
        a, b, c, d = signs
        f = (x+a)*(x**4+2*c) - x*(x**2+3*b)*(x**8+4*d)
        count = positive_count(f) + positive_count(f.subs(x, -x))
        assert count <= 2*(1+(2*3+3)*4)
        cases += 1
    print(f"Sharp examples p=1,2, {cases} two-product cases, pole and clearing checks passed.")


if __name__ == "__main__":
    main()
