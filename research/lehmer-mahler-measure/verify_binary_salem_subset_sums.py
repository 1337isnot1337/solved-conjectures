"""Check the real feedback and a simultaneous Salem return using integer intervals."""

from fractions import Fraction
from math import isqrt


SCALE = 10**70
EXPONENT = 3_006_193
BLOCK = 2_000


def multiply(left, right):
    """Outward product of intervals whose integer endpoints have denominator SCALE."""
    products = [a * b for a in left for b in right]
    return min(products) // SCALE, -(-max(products) // SCALE)


def subtract(left, right):
    return left[0] - right[1], left[1] - right[0]


def trace_polynomial_numerator(point):
    # SCALE**5 times q(point/SCALE) for Lehmer's real trace polynomial.
    result = 1
    for exponent, coefficient in enumerate((1, -5, -5, 4, 3), 1):
        result = result * point + coefficient * SCALE**exponent
    return result


def trace_root(tenths):
    left = tenths * SCALE // 10
    right = left + SCALE // 10
    sign = trace_polynomial_numerator(left) > 0
    assert (trace_polynomial_numerator(right) > 0) != sign
    while right - left > 1:
        mid = (left + right) // 2
        if (trace_polynomial_numerator(mid) > 0) == sign:
            left = mid
        else:
            right = mid
    return left, right


def dickson(index, trace):
    """Enclose z**index + z**(-index) from trace = z + z**(-1)."""
    two = (2 * SCALE, 2 * SCALE)
    first, second = two, trace
    for bit in bin(index)[2:]:
        middle = subtract(multiply(first, second), trace)
        if bit == "0":
            first, second = subtract(multiply(first, first), two), middle
        else:
            first, second = middle, subtract(multiply(second, second), two)
    return first


def verify_reductions():
    # Minpoly coefficients in ascending order, excluding the monic leading term.
    low = (1, 1, 0, -1, -1, -1, -1, -1, 0, 1)
    p, x, length = 20_051_389_204_313, 113, 15
    assert all(p % q for q in range(2, isqrt(p) + 1))
    assert (x**10 + sum(a * x**i for i, a in enumerate(low))) % p == 0
    assert 42 * Fraction(6, 5)**length * length**8 < p
    power = (1,) + (0,) * 9
    words = {(0,) * 10}
    for _ in range(length):
        words |= {tuple(a + b for a, b in zip(word, power)) for word in words}
        shifted = (0,) + power[:-1]
        power = tuple(a - b * power[-1] for a, b in zip(shifted, low))
    residues = {sum(a * x**i for i, a in enumerate(word)) % p for word in words}
    assert len(residues) == len(words) < 2**length

    p, x = 163, 3
    assert (x**10 + sum(a * x**i for i, a in enumerate(low))) % p == 0
    small = {0}
    for i in range(p):
        small |= {(a + pow(x, i, p)) % p for a in small}
        if len(small) == p:
            break
    assert len(small) == p
    print(f"{len(words)} distinct native 15-bit sums reduce injectively at the large "
          f"prime. All {p} residues appear at length {i + 1}.")


def main():
    compact = [trace_root(t) for t in (-19, -15, -6, 9)]
    real_trace = trace_root(20)
    beta_lo, beta_hi = Fraction(7, 6), Fraction(6, 5)
    assert beta_lo + 1 / beta_lo < Fraction(real_trace[0], SCALE)
    assert beta_hi + 1 / beta_hi > Fraction(real_trace[1], SCALE)
    assert beta_hi**3 < 2
    assert EXPONENT % 3 == 1 and EXPONENT >= 20
    assert (2 - beta_hi**3) * (1 + beta_lo**20) > beta_hi**2

    # Separate all eight eigenvalues z_i**(+/-3) by more than 1/10.
    # Distinct traces separate their real parts. In one trace pair the
    # squared separation is 4 - trace**2.
    cubed = sorted(dickson(3, t) for t in compact)
    assert all(v[0] - u[1] > SCALE // 5 for u, v in zip(cubed, cubed[1:]))
    assert all(4 * SCALE**2 - max(t[0]**2, t[1]**2) > SCALE**2 // 100
               for t in cubed)

    # For eight frequencies the squared frame has Gram diagonal BLOCK
    # and off-diagonals <= 2/(1/10). Real-part expansion has coefficient
    # squared norm 1/2, and each real inner product is at most sqrt(4).
    c_lower = Fraction(BLOCK - 7 * 20, 4)
    upper_norm_squared = sum(2 * SCALE + dickson(EXPONENT, t)[1] for t in compact)
    assert Fraction(upper_norm_squared, SCALE) < Fraction(1, 256)
    assert Fraction(BLOCK, 16) <= c_lower / 2

    print(f"Lehmer return M={EXPONENT}, block L={BLOCK}: "
          f"||E|| < 1/16, frame lower bound {c_lower}, real feedback verified.")
    verify_reductions()


if __name__ == "__main__":
    main()
