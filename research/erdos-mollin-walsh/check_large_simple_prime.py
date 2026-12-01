"""Verify the varying-base construction by modular arithmetic at test cutoffs."""
from math import isqrt, prod

from check_least_witness import pell_power
from check_simultaneous_pell import factors


def prime(n):
    return n >= 2 and factors(n) == {n: 1}


def check(cutoff):
    primes = [q for q in range(2, cutoff + 1) if prime(q)]
    upper = next(q for q in range(cutoff + 1, 2 * cutoff) if prime(q))
    z = isqrt(cutoff)
    base_multiple = 4 * prod(q for q in primes if q <= z) ** 2
    residue = upper * pow(base_multiple, -1, upper**2) % upper**2

    for t in (1, 2, 5, 13):
        x = base_multiple * (residue + upper**2 * t)
        d = x * x - 1
        selected = set()
        parent_steps = 0
        for p in primes:
            if p <= z:
                continue
            if x % p in (0, 1, p - 1):
                selected.add(p)
                continue
            order_bound = p - 1 if p % 4 == 1 else p + 1
            for r in factors(order_bound // 4):
                if r > z and r in selected and pell_power((x, 1), r, d, p)[0] == 0:
                    selected.add(p)
                    parent_steps += 1
        k = d * prod(selected)
        assert pell_power((x, 1), k, d, d)[1] == 0
        for p in primes:
            n = pell_power((x, 1), k, d, p * p)[0]
            assert n % p != 0 or n == 0
        n = pell_power((x, 1), k, d, upper**2)[0]
        assert n % upper == 0 and n != 0
        yield parent_steps


if __name__ == "__main__":
    for cutoff in (100, 300, 1000):
        print(f"cutoff {cutoff}: four bases passed, "
              f"{sum(check(cutoff))} inclusions through a parent")
