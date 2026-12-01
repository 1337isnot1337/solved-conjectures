"""Exact finite checks for varying the final witness in a CRT gap cover."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, isqrt, prod
from random import Random


def primes_through(limit):
    return [n for n in range(2, limit+1)
            if all(n % d for d in range(2, isqrt(n)+1))]


def check_phase_differences():
    rng = Random(208151)
    prime_pool = primes_through(313)
    comparisons = collisions = occupancy_checks = 0
    for trial in range(160):
        height = rng.randrange(12, 75)
        count = rng.randrange(3, min(height, 11))
        fixed = sorted(rng.sample([p for p in prime_pool if p > height], count))
        last = rng.choice([p for p in prime_pool if p > height and p not in fixed])
        moduli = [p*p for p in fixed]
        base = 36*prod(moduli)
        full = base*last*last
        h = rng.randrange(1, min(fixed))
        inverses = [pow(base//q, -1, q) for q in moduli]
        phases = [
            Fraction(h*b*pow(last, -2, q) % q, q)
            for b, q in zip(inverses, moduli)
        ]
        assert phases == [
            Fraction(h*pow(full//q, -1, q) % q, q) for q in moduli
        ]
        bins = [int(height*phase) for phase in phases]
        for i, j in combinations(range(count), 2):
            modulus = moduli[i]*moduli[j]
            target = h*(inverses[i]*moduli[j] - inverses[j]*moduli[i])
            assert gcd(target, modulus) == 1
            y = target*pow(last, -2, modulus) % modulus
            assert Fraction(y, modulus) == (phases[i] - phases[j]) % 1
            if bins[i] == bins[j]:
                assert height*min(y, modulus-y) <= modulus
                collisions += 1
            comparisons += 1

        good = [bins.count(b) for b in range(height)]
        last_phase = Fraction(h*pow(full//(last*last), -1, last*last) % (last*last),
                              last*last)
        other = [int(b == int(height*last_phase)) for b in range(height)]
        entropy_product = prod(n**n for n in good if n)
        assert entropy_product*count**count <= sum(n*n for n in good)**count
        assert prod((a+b)**(a+b) for a, b in zip(good, other) if a+b) <= (
            2**(count+1)*entropy_product
        )
        occupancy_checks += 1
    assert collisions > 0
    print(f"{comparisons:,} phase comparisons ({collisions:,} collisions) "
          f"and {occupancy_checks} entropy checks passed")


def check_cover_bookkeeping():
    primes = primes_through(313)
    checks = 0
    for height in range(4, 23):
        small = [p*p for p in primes if p*p <= height]
        large = [p*p for p in primes if p*p > height]
        best = None
        for residues in product(*(range(-1, q) for q in small)):
            phases = [(q, residue) for q, residue in zip(small, residues) if residue >= 0]
            offsets = [i for i in range(1, height+1)
                       if all(i % q != residue for q, residue in phases)]
            modulus = prod(q for q, _ in phases) * prod(large[:len(offsets)])
            if best is None or modulus < best[0]:
                best = modulus, phases, offsets
        modulus, phases, offsets = best
        k = len(offsets)
        next_square = next(q for q in large[k:] if q <= 4*large[k-1])
        assigned = phases + list(zip([*large[:k-1], next_square], offsets))
        replacement = prod(q for q, _ in assigned)
        assert modulus < replacement <= 4*modulus
        n = sum(-t*(replacement//q)*pow(replacement//q, -1, q)
                for q, t in assigned) % replacement
        assert 0 < n < replacement
        assert all(any((n+i) % q == 0 for q, _ in assigned)
                   for i in range(1, height+1))
        checks += 1
    print(f"{checks} finite minimum-cover and replacement checks passed")


def check_exponents():
    i_limit, j_limit, k_limit = Fraction(37, 18), Fraction(43, 18), Fraction(1627, 162)
    width, point_count = Fraction(1, 10), Fraction(1, 30)
    assert (4*i_limit - 3*j_limit)/k_limit == Fraction(171, 1627) > width
    s_weight = comb(14, 2) + comb(16, 2)
    assert s_weight == 211
    assert width*s_weight + 3*16 < 4*14 + point_count*comb(30, 2)
    assert width/3 == point_count
    assert 1-width+point_count == Fraction(14, 15)
    for j in range(1, 100):
        cutoff = Fraction(j, 1500)
        margin = (Fraction(1, 15)-cutoff)/2
        assert margin > 0 and cutoff+margin < Fraction(1, 15)
    print("99 exact cutoff checks and determinant inequalities passed")


if __name__ == "__main__":
    check_phase_differences()
    check_cover_bookkeeping()
    check_exponents()
