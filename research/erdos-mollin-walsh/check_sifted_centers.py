"""Check the Pell transfer from sifted bases without expanding the center."""
from math import gcd, isqrt

from check_least_witness import pell_power
from check_simultaneous_pell import factors


def verify(cutoff, prescribed):
    primes = [p for p in range(5, cutoff + 1)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    residue = next(m for m in range(1, 217)
                   if prescribed * m % 8 == 4 and prescribed * m % 27 == 10)
    for t in range(1, 100_001):
        m = residue + 216 * t
        x = prescribed * m
        if any(m % p == 0 or (x * x - 1) % p == 0
               or (prescribed % p == 0 and m % p in (1, p - 1)) for p in primes):
            continue
        if prescribed == 1 and any(e != 1 for e in factors(x // 4).values()):
            continue
        d = x * x - 1
        k = d // 9
        assert d == 9 * k and gcd(k, 6 * x) == 1
        assert all(k % p for p in primes)
        assert pell_power((x, 1), k, d, k)[1] == 0
        fac = factors(prescribed)
        for p in [2, 3, *primes]:
            e = 2 if p == 2 else fac.get(p, 0)
            n = pell_power((x, 1), k, d, p ** (e + 1))[0]
            assert n % (p ** e) == 0 and n != 0
        for p, e in factors(x).items():
            n = pell_power((x, 1), k, d, p ** (e + 1))[0]
            assert n % (p ** e) == 0 and n != 0
        return x
    raise AssertionError('sample search found no sifted base')


if __name__ == '__main__':
    for cutoff in (101, 307, 1009):
        for prescribed in (1, 175, cutoff):
            print(f'cutoff {cutoff}, prescribed {prescribed}, base {verify(cutoff, prescribed)}')
