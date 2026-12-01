"""Finite checks for phase crowding in squarefree-gap CRT permutations."""

from cmath import exp
from itertools import permutations
from math import factorial, gcd, pi, prod, sqrt
from random import Random


def phase(numerator, denominator):
    return exp(2j*pi*(numerator % denominator)/denominator)


def phase_bin(h, inverse, modulus, width):
    return width * ((h*inverse) % modulus) // modulus


def check_crt_bin_counts():
    rng = Random(208711)
    checked = 0
    for _ in range(60):
        moduli = rng.sample((9, 25, 49, 121), 2)
        inverses = [rng.choice([x for x in range(1, q) if gcd(x, q) == 1])
                    for q in moduli]
        width = rng.randrange(4, 9)
        allowed = [set(rng.sample(range(width), rng.randrange(1, width))) for _ in moduli]
        period = prod(moduli)
        local_counts = [
            sum(phase_bin(h, a, q, width) in bins for h in range(q))
            for a, q, bins in zip(inverses, moduli, allowed)
        ]
        in_first_period = [
            h for h in range(period)
            if all(phase_bin(h, a, q, width) in bins
                   for a, q, bins in zip(inverses, moduli, allowed))
        ]
        assert len(in_first_period) == prod(local_counts)
        k = rng.randrange(period, 3*period)
        actual = sum((k-h)//period+1 for h in in_first_period if h <= k)
        actual -= int(0 in in_first_period)
        assert actual * period <= 2*k*prod(local_counts)
        checked += 1
    return checked


def check_coefficients():
    rng = Random(208713)
    checked = 0
    for trial in range(24):
        m = 2 + trial % 4
        width = rng.randrange(m, 9)
        offsets = rng.sample(range(1, width+1), m)
        moduli = rng.sample((9, 25, 49, 121, 169, 289), m)
        modulus = 4*prod(moduli)
        inverses = [pow(modulus//q, -1, q) for q in moduli]
        fixed = (modulus//4)*pow(modulus//4, -1, 4)
        h = rng.randrange(modulus)
        perms = list(permutations(range(m)))

        matrix = [[phase(-h*a*t, q) for t in offsets] for a, q in zip(inverses, moduli)]
        permanent = sum(prod(matrix[i][p[i]] for i in range(m)) for p in perms)
        actual = 0
        for p in perms:
            residue = fixed - sum((modulus//q)*a*offsets[p[i]]
                                  for i, (a, q) in enumerate(zip(inverses, moduli)))
            actual += phase(h*residue, modulus)
        assert abs(actual - phase(h*fixed, modulus)*permanent) < 1e-9

        bins = [phase_bin(h, a, q, width) for a, q in zip(inverses, moduli)]
        occupancies = [bins.count(b) for b in bins]
        k = rng.randrange(1, m+1)
        largest = sorted(occupancies, reverse=True)[:k]
        assert prod(largest)**m >= prod(occupancies)**k

        weighted = [[z/sqrt(count) for z in row]
                    for row, count in zip(matrix, occupancies)]
        permanent_weighted = sum(prod(weighted[i][p[i]] for i in range(m)) for p in perms)
        tensor_coefficient = sum(
            prod(weighted[p[i]][q[i]] for i in range(m))
            for p in perms for q in perms
        )/factorial(m)
        assert abs(tensor_coefficient-permanent_weighted) < 1e-9
        checked += 1
    return checked


if __name__ == "__main__":
    print(f"{check_crt_bin_counts()} finite CRT bin counts passed")
    print(f"{check_coefficients()} permutation, tensor and entropy checks passed")
