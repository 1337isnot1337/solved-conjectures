"""Replay a prime-cofactor construction using exact small local groups."""
from math import gcd, isqrt, lcm


def local_class(base, target, prime):
    """Return log_base(target) and the order, when the logarithm is a unit."""
    value = 1
    exponent = 0
    logarithm = None
    while True:
        if value == target % prime:
            logarithm = exponent
        value = value * base % prime
        exponent += 1
        if value == 1:
            break
    if logarithm is None or gcd(logarithm, exponent) != 1:
        return None
    return logarithm, exponent


def join(a, period, b, order):
    common = gcd(period, order)
    if (a - b) % common:
        return None
    reduced = order // common
    shift = ((b - a) // common) * pow(period // common, -1, reduced)
    combined = lcm(period, order)
    return (a + period * shift) % combined, combined


def primes(limit):
    return [p for p in range(3, limit, 2)
            if all(p % a for a in range(3, isqrt(p) + 1, 2))]


def check(k, steps=6):
    m, a, period, last = 1, 0, 1, 2
    for _ in range(steps):
        for p in primes(1000):
            if p <= last or period % p == 0:
                continue
            local = local_class(pow(2, m, p), k, p)
            if local is None:
                continue
            combined = join(a * pow(p, -1, period), period, *local)
            if combined is None:
                continue
            m *= p
            a, period = combined
            assert gcd(a, period) == 1
            for t in (a + period, a + 2 * period):
                assert pow(2, m * t, m) == k % m
            print(k, p, m, a, period)
            last = p
            break
        else:
            raise ValueError(f'bounded diagnostic stopped at core {m}')


if __name__ == '__main__':
    for residue in (3, -3, 6):
        check(residue)
