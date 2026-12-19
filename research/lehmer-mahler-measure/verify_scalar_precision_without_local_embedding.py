"""Exact finite checks for the scalar trace obstruction at 17."""

from math import gcd

PRIME = 17


def psi(trace):
    return trace**3 - 3 * trace + 1


def primitive_trace(precision):
    residue = 7
    modulus = PRIME
    for _ in range(1, precision):
        derivative = 3 * residue**2 - 3
        lift = -(psi(residue) // modulus) * pow(derivative, -1, PRIME)
        residue += (lift % PRIME) * modulus
        modulus *= PRIME
    assert psi(residue) % modulus == 0
    return residue


def construct(precision):
    power = PRIME**precision
    modulus = power * PRIME
    center = primitive_trace(precision + 1)
    unit = 1 if precision % 2 else 3
    coefficient = ((2 - center**2 + unit * power) * pow(center, -1, modulus)) % modulus
    if coefficient < 2:
        coefficient += modulus
    multiplier = (-(2 * center + coefficient) * pow(144 * (center - coefficient), -1, power)) % power
    exponent = 144 * (multiplier or power)
    return center, coefficient, exponent


def multiply(left, right, modulus):
    """Multiply Taylor jets modulo both the modulus and the cubic term."""
    return tuple(
        sum(left[i] * right[k - i] for i in range(k + 1)) % modulus
        for k in range(3)
    )


def subtract(left, right, modulus):
    return tuple((a - b) % modulus for a, b in zip(left, right))


def trace_power(index, center, modulus):
    """Evaluate C_index at center + epsilon using the double-angle identities."""
    two = (2, 0, 0)
    trace = (center, 1, 0)
    low, high = two, trace
    for bit in bin(index)[2:]:
        middle = subtract(multiply(low, high, modulus), trace, modulus)
        if bit == "0":
            low, high = subtract(multiply(low, low, modulus), two, modulus), middle
        else:
            low, high = middle, subtract(multiply(high, high, modulus), two, modulus)
    return low


def host_jet(center, coefficient, exponent, modulus):
    first = trace_power(exponent + 2, center, modulus)
    second = trace_power(exponent - 1, center, modulus)
    return tuple((a + coefficient * b) % modulus for a, b in zip(first, second))


def verify_quartic():
    coefficient = 241
    slope, constant = coefficient**2 - 1, 1 - 2 * coefficient
    resultant = constant**2 - coefficient * constant * slope - 2 * slope**2
    assert abs(resultant) == PRIME**2 * 73 * 647
    assert coefficient**2 + 8 == PRIME**2 * 201
    assert pow(201, 8, PRIME) == 16
    roots = lambda modulus: [
        t for t in range(modulus)
        if (t*t + coefficient*t - 2) % modulus == 0 and psi(t) % modulus == 0
    ]
    assert roots(PRIME**2) == [75]
    assert roots(PRIME**3) == []


def verify_family(precision):
    center, coefficient, exponent = construct(precision)
    power = PRIME**precision
    modulus = power * PRIME
    assert exponent % (144 * PRIME) == 0
    assert gcd(2 * exponent + 1, 3) == 1
    assert coefficient > 1 and coefficient % PRIME == 3
    constant, linear, quadratic = host_jet(center, coefficient, exponent, modulus)
    unit = 1 if precision % 2 else 3
    assert constant == unit * power
    assert linear % power == 0 and quadratic % PRIME == 1
    assert (linear - ((exponent + 2) * center - coefficient * (exponent - 1))) % modulus == 0
    if precision % 2 == 0:
        assert pow(-unit, (PRIME - 1) // 2, PRIME) == PRIME - 1
    for residue in range(PRIME):
        value = host_jet(residue, coefficient, exponent, PRIME)[0]
        assert value == (residue - 7)**2 % PRIME
        if psi(residue) % PRIME == 0 and residue != 7:
            assert value != 0


def main():
    assert [v for v in range(PRIME) if psi(v) % PRIME == 0] == [7, 13, 14]
    assert pow(7**2 - 4, 8, PRIME) == PRIME - 1
    verify_quartic()
    for precision in range(1, 13):
        verify_family(precision)
    print("Quartic resultant and exact scalar precision 2 verified.")
    print("All twelve precisions passed the local Taylor and residue tests.")


if __name__ == "__main__":
    main()
