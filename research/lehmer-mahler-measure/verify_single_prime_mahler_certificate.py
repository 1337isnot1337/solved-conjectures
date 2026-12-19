"""Verify one prime-field certificate at the illustrative threshold 19/10."""

from fractions import Fraction
from math import factorial


def endpoints(prime, multiplier, width, cap):
    values = {0}
    power = 1
    for _ in range(width):
        values = {
            (value + digit * power) % prime
            for value in values
            for digit in range(cap + 1)
        }
        power = power * multiplier % prime
    return values


def main():
    threshold = Fraction(19, 10)
    prime = 2808334678964783572842446849
    multiplier = 1803983064196720679612577440
    width = 13
    cap = 2
    assert prime == 2323 * 2**80 + 1
    assert pow(multiplier, (prime - 1) // 2, prime) == prime - 1
    # Proth's criterion proves primality. The order of the square is a
    # multiple of 2**79 since the order of the multiplier contains 2**80.
    assert 2323 < 2**80 and (2**79) ** 3 > prime
    assert 2**80 > 2 * width**2
    assert (multiplier**2 - multiplier - 1) % prime == 0

    # ln(16*width) < 27/5, and pi > 3.14, give q_width = 2.
    assert sum(Fraction(27, 5) ** i / factorial(i) for i in range(12)) > 16 * width
    assert threshold**2 * Fraction(27, 5) < 2 * Fraction(314, 100) ** 2
    assert 28 < 8 * threshold**2 <= 29
    assert (16 * width) ** 29 < 2 ** (112 * cap)
    assert (cap**2 * width**3) ** (width - 1) < prime**2
    binary = len(endpoints(prime, multiplier, width, 1))
    wide = len(endpoints(prime, multiplier, width, cap))
    assert (binary, wide) == (986, 3915)
    assert wide < threshold**width
    full_width = prime.bit_length() - 1
    assert full_width == 7 * width
    assert binary**7 < threshold**full_width
    # The trimmed binary collision T**2 - T - 1 is irreducible over Q.
    # At threshold B=19/10, B**2-B-1>0 proves its positive root is below B.
    assert threshold**2 - threshold - 1 > 0
    print(f"Passed at p={prime}, x={multiplier}, m={full_width}, k=1, r={width}.")
    print(f"Binary prefix size {binary}, twofold sumset size {wide}.")
    print("Recovered T^2-T-1, of Mahler measure (1+sqrt(5))/2.")


if __name__ == "__main__":
    main()
