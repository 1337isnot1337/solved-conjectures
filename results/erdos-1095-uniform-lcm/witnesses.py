"""Reconstruct each interval witness and check the binomial conditions by Lucas's theorem."""
from math import comb, factorial, gcd, isqrt, lcm, prod
from pathlib import Path


def primes_up_to(n):
    flags = bytearray([1]) * (n + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            flags[p * p::p] = bytes(1 + (n - p * p) // p)
    return [p for p in range(2, n + 1) if flags[p]]


def lcm_up_to(n, primes):
    powers = []
    for p in primes:
        if p > n:
            break
        power = p
        while power * p <= n:
            power *= p
        powers.append(power)
    return prod(powers)


def check_row(line, expected, primes):
    kind, *words = line.split()
    a, b, *data = map(int, words)
    assert a == expected and a <= b <= 100_000
    relevant = [p for p in primes if p <= b]
    if kind == 'N':
        n, = data
    else:
        assert kind == 'B'
        s, h, t = data
        assert 0 <= s <= b and 2 <= h <= b + 1 and t >= 1
        numerator = t * lcm_up_to(b, relevant) * prod(p for p in relevant if p <= s)
        divisor = prod(p for p in relevant if p >= h)
        quotient, remainder = divmod(numerator, divisor)
        assert remainder == 0
        n = quotient - 1
    assert b + 1 < n < lcm_up_to(a, relevant), (a, b, 'witness size')
    for p in relevant:
        left, right = max(a, p), b
        modulus = p
        while modulus <= b:
            modulus *= p
        digits = n % modulus
        place = 1
        while right:
            maximum = right % p if left // p == right // p else p - 1
            assert digits % p >= maximum, (a, b, p, place)
            left //= p
            right //= p
            digits //= p
            place *= p
    return b + 1


def main():
    if not __debug__:
        raise RuntimeError('Run the verifier with assertions enabled.')
    for k, expected in zip(range(2, 7), (6, 7, 7, 23, 62), strict=True):
        n = next(n for n in range(k + 2, expected + 1) if gcd(comb(n, k), factorial(k)) == 1)
        assert n == expected
        assert (n >= lcm(*range(1, k + 1))) == (k in (2, 3, 6))
    print('Checked the five minima at indices 2 through 6.', flush=True)
    primes = primes_up_to(100_000)
    lines = Path(__file__).with_name('cert.txt').read_text().splitlines()
    expected = 7
    for line in lines:
        expected = check_row(line, expected, primes)
    assert expected == 100_001
    print(f'Verified {len(lines)} intervals covering 7 through 100000.')


if __name__ == '__main__':
    main()
