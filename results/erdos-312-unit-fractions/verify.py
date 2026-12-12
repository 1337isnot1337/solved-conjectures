"""Finite exact checks for the unit-fraction reduction and random subsum."""

from fractions import Fraction as F
from itertools import product
from math import isqrt, lcm


def require(condition, witness):
    if not condition:
        raise ArithmeticError(witness)


def prime_factors(n):
    factors = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors.append(d)
            n //= d
        d += 1
    if n > 1:
        factors.append(n)
    return factors


def sums(items, unit):
    bits = 1
    for n in items:
        bits |= bits << (unit // n)
    return bits


def check_compression():
    support = (2, 3, 4, 6, 8, 9, 12)
    unit = lcm(*support)
    checked = 0
    for counts in product(range(4), repeat=len(support)):
        items = [n for n, count in zip(support, counts) for _ in range(count)]
        prefix = [1]
        for n in items:
            prefix.append(prefix[-1] | (prefix[-1] << (unit // n)))
        best = (prefix[-1] & ((1 << (unit + 1)) - 1)).bit_length() - 1
        if best == unit:
            continue
        remainder = []
        target = best
        for n, possible in zip(reversed(items), reversed(prefix[:-1])):
            if (possible >> target) & 1:
                remainder.append(n)
            else:
                target -= unit // n
        require(target == 0, counts)
        require(all(unit // n > unit - best for n in remainder), counts)
        allowed = sums(remainder, unit)
        for index in (0, -1):
            work = remainder.copy()
            while True:
                moves = [(n, p) for n in sorted(set(work)) for p in prime_factors(n)
                         if work.count(n) >= p]
                if not moves:
                    break
                n, p = moves[index]
                for _ in range(p):
                    work.remove(n)
                work.append(n // p)
            require(1 not in work, counts)
            require(all(work.count(n) < min(prime_factors(n)) for n in set(work)), counts)
            lifted = sums(work, unit)
            require(lifted.bit_length() == allowed.bit_length(), counts)
            require(lifted & ~allowed == 0, counts)
        checked += 1
    return checked


def check_windows():
    # Half-integer centers and radii include the nearest-multiple ties.
    denominators = range(4, 121)
    checked = 0
    for center in range(25, 601):
        for radius in (1, 2, 7, 16, 23):
            window = range((center - radius + 1) // 2, (center + radius) // 2 + 1)
            direct = {n for n in denominators
                      if abs(center - 2 * n * ((center + n) // (2 * n))) <= radius}
            via_cofactor = set()
            for a in range(1, 61):
                hits = [q // a for q in window if q % a == 0]
                require(len(hits) <= 1 + radius // a, (a, center, radius))
                for h in hits:
                    for p in prime_factors(h):
                        n = a * p
                        if n in denominators and p == max(prime_factors(n)):
                            via_cofactor.add(n)
            require(via_cofactor == direct, (center, radius))
            checked += 1
    return checked


def check_mixture():
    primes = [n for n in range(29, 700)
              if all(n % d for d in range(2, isqrt(n) + 1))]
    scales = (3, 6, 12)
    shares = [F(j + 1, 8 * 2**j) for j in range(len(scales))]
    shares[-1] += 1 - sum(shares)
    probabilities = [2 * b / sum(F(p // s, p) for p in primes)
                     for b, s in zip(shares, scales)]
    require(0 < sum(probabilities) <= F(1, 2), probabilities)
    mean = variance = F(0)
    for p in primes:
        # Enumerate the actual integer outcomes, including all sources of zero.
        law = [1 - sum(probabilities)] + [F(0)] * (p // scales[0])
        for s, theta in zip(scales, probabilities):
            for k in range(p // s + 1):
                law[k] += theta / (p // s + 1)
        require(sum(law) == 1 and min(law) >= 0, p)
        local_mean = sum(F(k, p) * prob for k, prob in enumerate(law))
        mean += local_mean
        variance += sum(F(k, p)**2 * prob for k, prob in enumerate(law)) - local_mean**2
    require(mean == 1, mean)
    require(shares[0] / (24 * scales[0]) <= variance <= F(1, scales[0]), variance)
    return len(primes)


if __name__ == "__main__":
    print(f"Positive-gap multisets checked in both compression orders: {check_compression()}")
    print(f"Windows matched by direct residues and by cofactors: {check_windows()}")
    print(f"Prime laws checked with exact mean and variance bounds: {check_mixture()}")
