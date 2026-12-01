"""Check the three-state test with exact arithmetic and sample actual prime gaps."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import floor, isqrt


def guard_length(n):
    return ((n + 2)**4 - 1).bit_length()


def cell(half_gaps):
    numerator = 0
    for index, gap in enumerate(half_gaps):
        value = gap if index < 2 else gap - gap % 2
        numerator = 2 * numerator + value
    return (3 * numerator // (2 << len(half_gaps))) % 3


def verify_arcs():
    cases = 0
    for length in (2, 3, 4, 5):
        for gaps in product((1, 2, 3, 4), repeat=length):
            state = cell(gaps)
            for tail in (Fraction(0), Fraction(1, 7), Fraction(2**length, 12)):
                future = tail
                for h in reversed(gaps):
                    future = (h + future) / 2
                start = Fraction(2 * state, 3)
                assert (future - start) % 2 < 1
                phase = future - floor(future)
                allowed = [c for c in (0, 1) if (phase+c-start) % 2 < 1]
                assert allowed == [floor(future) % 2]
                cases += 1
    return cases


def first_primes(count):
    bound = 2 * count
    while True:
        sieve = bytearray(b'\x01') * (bound + 1)
        sieve[:2] = bytes(2)
        for p in range(2, isqrt(bound) + 1):
            if sieve[p]:
                sieve[p*p::p] = bytes(1 + (bound-p*p)//p)
        primes = [p for p, ok in enumerate(sieve) if ok]
        if len(primes) >= count:
            return primes[:count]
        bound *= 2


def sample_ranks(first, periods):
    stop = 2 * first
    primes = first_primes(stop + guard_length(stop) + 2)
    # Use the mathematical prime ranks, starting at one.
    half = [0] + [(b-a)//2 for a, b in zip(primes, primes[1:])]
    tables = {period: defaultdict(lambda: [0, 0]) for period in periods}
    for n in range(first, stop):
        state = cell(half[n+1:n+1+guard_length(n)])
        for period, counts in tables.items():
            counts[n % period, state][half[n] % 2] += 1
    for period, counts in tables.items():
        minority = sum(min(pair) for pair in counts.values())
        print(f't={period}: {len(counts)} occupied cells, {minority}/{first} minority starts')


if __name__ == '__main__':
    print(f'{verify_arcs()} exact endpoint tests passed')
    sample_ranks(65536, (1, 2, 8, 31, 64))
