"""Exact primitive index decomposition, local depths, and Coxeter multiplicities."""

from functools import lru_cache
from itertools import combinations
from math import prod

from verify_prime_time_power_order_growth import gcd_poly, index, prime, valuation
from verify_ramified_power_order_multiplicities import poly_product, split_polynomial
from verify_residue_quotient_orders import divisors, finite_order
from verify_signed_support_patterns import remainder


def evaluate(coeffs, x):
    return sum(c * x ** i for i, c in enumerate(coeffs))


def roots_at_precision(poly, p, exponent):
    roots = [a for a in range(p) if evaluate(poly, a) % p == 0]
    derivative = [i * c for i, c in enumerate(poly) if i]
    assert all(evaluate(derivative, a) % p for a in roots)
    modulus = p
    for _ in range(1, exponent):
        roots = [a + modulus * ((-(evaluate(poly, a) // modulus)
                 * pow(evaluate(derivative, a), -1, p)) % p) for a in roots]
        modulus *= p
    return roots, modulus


def check_indices(poly):
    @lru_cache(maxsize=None)
    def native(n):
        return index(poly, n)

    @lru_cache(maxsize=None)
    def primitive(n):
        if n == 1:
            return 1
        factor = prod(primitive(k) for k in divisors(n) if k < n)
        quotient, remainder = divmod(native(n), factor)
        assert not remainder and quotient > 0
        return quotient

    divisions = 0
    for j in range(1, 13):
        for q in (13, 17, 19, 23):
            assert native(q*j) == native(j) * prod(primitive(q*m) for m in divisors(j))
            assert valuation(native(q*j) // native(j), q) <= (len(poly)-1)*(len(poly)-2)//2
            divisions += 1
    comparisons = positive = 0
    for p in range(3, 350):
        if not prime(p):
            continue
        if sum(evaluate(poly, a) % p == 0 for a in range(p)) != len(poly) - 1:
            continue
        for n in range(2, 46):
            if n % p == 0:
                continue
            depth = valuation(primitive(n), p)
            lifted, modulus = roots_at_precision(poly, p, depth + 1)
            local = 0
            for x, y in combinations(lifted, 2):
                if finite_order(x * pow(y, -1, p) % p, p) != n:
                    continue
                difference = (pow(x, n, modulus) - pow(y, n, modulus)) % modulus
                assert difference != 0
                local += valuation(difference, p)
            assert local == depth
            comparisons += 1
            positive += depth > 0
    assert positive
    return divisions, comparisons, positive


def trim(poly):
    while poly and not poly[-1]:
        poly.pop()
    return poly


def gcd_degree(first, second, p):
    a, b = trim([c % p for c in first]), trim([c % p for c in second])
    while b:
        inverse = pow(b[-1], -1, p)
        while len(a) >= len(b):
            shift, quotient = len(a) - len(b), a[-1] * inverse % p
            for j, c in enumerate(b):
                a[shift + j] = (a[shift + j] - quotient * c) % p
            trim(a)
        a, b = b, a
    return len(a) - 1


def check_coxeter():
    rotations = derivatives = 0
    for j in range(8, 44):
        coeffs = [-1, 0, 1, 1] + [0] * j
        coeffs[j], coeffs[j+1], coeffs[j+3] = -1, -1, 1
        for p in (2, 3, 5, 7, 11, 13, 17, 23):
            derivative = [i*c for i, c in enumerate(coeffs) if i]
            assert gcd_degree(coeffs, derivative, p) <= 6
            derivatives += 1
            for xi in range(2, p):
                rotated = [c * pow(xi, i, p) for i, c in enumerate(coeffs)]
                assert gcd_degree(coeffs, rotated, p) <= 6
                rotations += 1
    return derivatives, rotations


def check_unramified_pairs():
    p, period, exponent = 71, 5040, 8628
    f, g = [-1, -1, 0, 1], [1, 0, -1, -1]

    def h(x, j, modulus):
        return (pow(x, j, modulus)*evaluate(f, x) - evaluate(g, x)) % modulus

    def derivative(x, j):
        return (j*pow(x, j-1, p)*evaluate(f, x) + pow(x, j, p)*(3*x*x-1)
                + 2*x + 3*x*x) % p

    def eliminant(z):
        rotated_f = [c*z**k for k, c in enumerate(f)]
        rotated_g = [c*z**k for k, c in enumerate(g)]
        return [z**18*a-b for a, b in zip(poly_product(rotated_f, g),
                                          poly_product(rotated_g, f))]

    def monic(coeffs):
        return [c * pow(coeffs[-1], -1, p) % p for c in coeffs]

    # All six possible roots of each eliminant have order dividing 5040.
    # Reduce before every multiplication, including for the reference H_8628.
    def power_x(k, modulus):
        value, base = [1], [0, 1]
        while k:
            if k % 2:
                value = [c % p for c in remainder(poly_product(value, base), modulus)]
            base = [c % p for c in remainder(poly_product(base, base), modulus)]
            k //= 2
        return value

    def check_gcd(coeffs, expected_roots):
        modulus = monic(coeffs)
        assert power_x(period, modulus) == [1] + [0]*(len(modulus)-2)
        h_reduced = poly_product(f, power_x(exponent, modulus))
        for i, c in enumerate(g):
            h_reduced[i] -= c
        common = monic(gcd_poly(modulus, h_reduced, p))
        assert common == [c % p for c in split_polynomial(expected_roots)]

    critical = [34, 33, 35, 39, 35, 33, 34]
    for x in range(7):
        fx, gx = evaluate(f, x), evaluate(g, x)
        assert (evaluate(critical, x) - 37*fx*gx
                - x*((3*x*x-1)*gx - fx*(-2*x-3*x*x))) % p == 0
    check_gcd(critical, [])
    for z, roots in ((5, [36, 43]), (25, []), (54, []), (57, [38, 2])):
        assert finite_order(z, p) == 5
        check_gcd(eliminant(z), roots)

    assert finite_order(36, p) == finite_order(38, p) == 35
    assert (exponent % 30, exponent % p) == (18, 37)
    assert [derivative(x, exponent) for x in (36, 38)] == [11, 13]
    e = eliminant(5)
    assert evaluate([i*c for i, c in enumerate(e) if i], 36) % p == 48
    assert evaluate(f, 36) % p and evaluate(f, 38) % p

    def unique_digit(start, step, test):
        matches = [start + step*k for k in range(p) if test(start + step*k)]
        assert len(matches) == 1
        return matches[0]

    z, w, j, modulus = 5, 36, 18, p
    exact_depths = []
    for depth in range(1, 9):
        following = modulus*p
        z = unique_digit(z, modulus, lambda x: pow(x, 5, following) == 1)
        e = eliminant(z)
        w = unique_digit(w, modulus, lambda x: evaluate(e, x) % following == 0)
        step = (p-1)*(modulus//p)
        matching = unique_digit(j, step, lambda k: h(w, k, following) == 0)
        assert h(z*w, matching, following) == 0
        if depth == 1:
            assert (z, w, matching, pow(w, 70, following)) == (1922, 1456, 3658, 1989)
        else:
            # Select a different last digit and impose the reference exponent
            # modulo 5040. This makes the depth exact and the factor native.
            chosen = matching + step
            stride = p*step
            crt = ((exponent-chosen)//70 * pow(stride//70, -1, period//70)) % (period//70)
            chosen += stride*crt
            assert chosen % period == exponent % period
            assert valuation(h(w, chosen, following), p) == depth
            x = unique_digit(w % modulus, modulus, lambda t: h(t, chosen, following) == 0)
            y = unique_digit(z*w % modulus, modulus, lambda t: h(t, chosen, following) == 0)
            ratio = y * pow(x, -1, following) % following
            assert valuation(pow(ratio, 5, following)-1, p) == depth
            exact_depths.append(depth)
        j, modulus = matching, following
    return exact_depths


if __name__ == "__main__":
    for poly in ([1, -3, 1], [1, -2, 0, -2, 1]):
        print("Index splittings, local depths, positive depths:", check_indices(poly))
    print("Coxeter derivative and rotation tests:", check_coxeter())
    print("Four ordered pairs at 71, native exact depths:", check_unramified_pairs())
