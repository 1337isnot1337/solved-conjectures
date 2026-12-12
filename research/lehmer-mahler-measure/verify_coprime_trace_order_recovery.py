"""Finite-field and characteristic-zero checks for coprime trace-order recovery."""

from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod


def prime_divisors(n):
    return [p for p in range(2, n + 1)
            if n % p == 0 and all(p % q for q in range(2, int(p ** 0.5) + 1))]


def chebyshev_period(polynomial, modulus):
    """C_n(T) in (Z/modulus)[T]/polynomial, exhausting one entire period."""
    d = len(polynomial) - 1

    def multiply_t(vector):
        return tuple(((vector[i - 1] if i else 0) - vector[-1] * polynomial[i])
                     % modulus for i in range(d))

    one = (1,) + (0,) * (d - 1)
    start = (tuple(2 * a % modulus for a in one), multiply_t(one))
    previous, current = start
    values = []
    while True:
        values.append(previous)
        following = tuple((a - b) % modulus
                          for a, b in zip(multiply_t(current), previous))
        previous, current = current, following
        if (previous, current) == start:
            return values


def check_small_algebras():
    count = 0
    for p, d in [(2, 2), (2, 3), (3, 2)]:
        for coefficients in product(range(p), repeat=d):
            values = chebyshev_period(coefficients + (1,), p)
            period = len(values)
            for tail in product(range(p), repeat=d - 1):
                if not any(tail):
                    continue
                word = [sum(a * b for a, b in zip(tail, vector[1:])) % p
                        for vector in values]
                assert any(word)
                bad = [m for m in range(1, period + 1) if period % m == 0
                       and not any(word[::m])]
                for size in range(1, len(bad) + 1):
                    for menu in combinations(bad, size):
                        if all(gcd(a, b) == 1 for a, b in combinations(menu, 2)):
                            assert 2 ** size <= 2 * d
                count += 1
    return count


def poly_product_by_root(poly, root, p):
    return [((poly[i - 1] if i else 0) - root * (poly[i] if i < len(poly) else 0)) % p
            for i in range(len(poly) + 1)]


def evaluate(poly, x):
    result = 0
    for coefficient in reversed(poly):
        result = result * x + coefficient
    return result


def sharp_salem_example(primes, p):
    s = len(primes)
    period = prod(primes)
    assert s % 2 == 0 and (p - 1) % period == 0
    assert prime_divisors(p) == [p]
    generator = next(g for g in range(2, p)
                     if all(pow(g, (p - 1) // q, p) != 1 for q in prime_divisors(p - 1)))
    factors = [pow(generator, (p - 1) // q, p) for q in primes]
    signed_roots = {}
    traces = {}
    for signs in product((-1, 1), repeat=s):
        x = prod(pow(z, e, p) for z, e in zip(factors, signs)) % p
        assert x not in signed_roots
        signed_roots[x] = prod(signs)
        t = (x + pow(x, -1, p)) % p
        assert traces.setdefault(t, prod(signs)) == prod(signs)
    assert len(traces) == 2 ** (s - 1) and not sum(traces.values())
    word = [sum(weight * pow(x, k, p) for x, weight in signed_roots.items()) % p
            for k in range(period)]
    for k, value in enumerate(word):
        assert value == prod(pow(z, k, p) - pow(z, -k, p) for z in factors) % p
        assert bool(value) == (gcd(k, period) == 1)
    shifts = [(period // q) * pow(period // q, -1, q) for q in primes]
    subsets = sorted((set(i for i, present in enumerate(mask) if present)
                      for mask in product((0, 1), repeat=s)), key=lambda a: (len(a), sorted(a)))
    for a in subsets:
        for b in subsets:
            index = 1 - sum(shifts[i] for i in a) + sum(shifts[i] for i in b)
            if a - b:
                assert word[index % period] == 0
            elif a == b:
                assert word[index % period] == word[1] != 0

    # Impose Eisenstein at 2 and prescribe the complete trace algebra at p.
    poly = [1]
    for t in traces:
        poly = poly_product_by_root(poly, t, p)
    for i in range(len(poly) - 1):
        required = 2 if i == 0 else 0
        poly[i] += p * ((required - poly[i]) * pow(p, -1, 4) % 4)
    d = len(traces)
    prev, v = [], [1]
    for _ in range(d - 1):
        following = [0] + v
        for i, coefficient in enumerate(prev):
            following[i] -= coefficient
        prev, v = v, following
    for i, coefficient in enumerate(v):
        poly[i] -= 40000 * p * coefficient
    assert poly[-1] == 1 and poly[0] % 4 == 2
    assert all(a % 2 == 0 for a in poly[:-1])
    assert all(evaluate(poly, t) % p == 0 for t in traces)
    values = [evaluate(poly, Fraction(i, 64)) for i in range(-128, 129)]
    signs = [1 if value > 0 else -1 for value in values if value]
    assert sum(a != b for a, b in zip(signs, signs[1:])) == d - 1
    assert evaluate(poly, 2) < 0 < evaluate(poly, 2 - poly[-2] + 2 * d)
    assert sum(bool(v) for v in word) == prod(q - 1 for q in primes)
    return period, len(traces), len(subsets)


def check_prime_power_depths():
    # Here C_1(T)=T and the chosen functional is its linear coefficient / 9.
    values = chebyshev_period((-2, 0, 1), 9)
    periods = len(values)
    for m in range(1, periods + 1):
        sampled = [v[1] for v in values[::gcd(m, periods)]]
        denominator = 9 // gcd(9, *sampled)
        assert (denominator < 9) == all(v % 3 == 0 for v in sampled)
        assert (denominator == 1) == all(v % 9 == 0 for v in sampled)
    return periods


def traces_of_basis(poly):
    """Newton sums through degree d-1, including the trace of 1."""
    degree = len(poly) - 1
    sums = [degree]
    for k in range(1, degree):
        sums.append(-k * poly[degree - k] -
                    sum(poly[degree - j] * sums[k - j] for j in range(1, k)))
    return sums


def check_intrinsic_fibers():
    # The first two trace polynomials reduce irreducibly at p. The last
    # is Eisenstein and totally ramified at 3, with triple residue root 0.
    examples = [
        ((10, 2, -12, 1), 3, 3, False),
        ((21, 81, 0, -36, 1), 2, 4, False),
        ((3, 0, -3, 1), 3, 3, True),
    ]
    counts = []
    for poly, p, modulus, totally_ramified in examples:
        degree = len(poly) - 1
        lifted = chebyshev_period(poly, modulus)
        reduced = chebyshev_period(poly, p)
        basis = traces_of_basis(poly)
        if totally_ramified:
            assert not any(a % p for a in poly[:-1])
        else:
            assert len({reduced[(p ** j) % len(reduced)]
                        for j in range(degree)}) == degree
            assert all(evaluate(poly, x) % p != 0 for x in range(p))
            if degree == 4:
                # The sole monic irreducible quadratic over F_2 is T²+T+1.
                assert [a % 2 for a in poly] == [1, 1, 0, 0, 1]
        losses = []
        common_values = {}
        distinct_original = 1 if totally_ramified else degree
        for m in range(1, len(lifted) + 1):
            power_traces = [sum(a * b for a, b in
                                zip(basis, lifted[m * j % len(lifted)]))
                            for j in range(1, degree)]
            common = gcd(degree, *power_traces)
            common_values[m] = common
            if totally_ramified:
                distinct_powered = 1
            else:
                distinct_powered = len({reduced[(m * p ** j) % len(reduced)]
                                        for j in range(degree)})
            assert degree % (distinct_powered * common) == 0
            prime_free_part = m
            while prime_free_part % p == 0:
                prime_free_part //= p
            assert distinct_original * common <= degree * prime_free_part
            if common == modulus:
                losses.append(m)
        assert losses
        for m, n in combinations(common_values, 2):
            e = gcd(m, n)
            while e % p == 0:
                e //= p
            assert common_values[m] * common_values[n] * distinct_original <= 2 * degree**2 * e
        if not totally_ramified:
            bad = [m for m, g in common_values.items() if g > 1]
            for size in range(1, len(bad) + 1):
                for menu in combinations(bad, size):
                    if all(gcd(m, n) == 1 for m, n in combinations(menu, 2)):
                        assert prod(common_values[m] for m in menu) <= 2 * degree
        counts.append((degree, modulus, len(lifted), losses[0]))
    return counts


if __name__ == "__main__":
    print("trace degree, prime power, period, first full numerator divisibility:",
          check_intrinsic_fibers())
    print("small finite recurrence/functionals:", check_small_algebras())
    print("prime-square sample period:", check_prime_power_depths())
    for primes, prime_field in [((3, 5), 31), ((3, 5, 7, 11), 2311)]:
        print("period, Salem trace degree, triangular rank:",
              sharp_salem_example(primes, prime_field))
