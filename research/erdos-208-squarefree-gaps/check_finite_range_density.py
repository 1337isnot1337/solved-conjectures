"""Check the least-witness decomposition and its finite Bonferroni counts."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def crt(conditions):
    residue, modulus = 0, 1
    for value, next_modulus in conditions:
        lift = (value - residue) * pow(modulus, -1, next_modulus) % next_modulus
        residue += modulus * lift
        modulus *= next_modulus
    return residue, modulus


def count_class(start, limit, conditions):
    residue, modulus = crt(conditions)
    return (limit - residue) // modulus - (start - 1 - residue) // modulus


def check_model(offsets, primes, endpoints=()):
    total = Fraction(0)
    avoid_ends = len(endpoints)
    for witnesses in permutations(primes, len(offsets)):
        density = Fraction(1, prod(p**2 for p in witnesses))
        for p in primes:
            if p not in witnesses:
                avoid = avoid_ends + sum(p < w for w in witnesses)
                density *= Fraction(p**2 - avoid, p**2)
        total += density
    direct = sum(
        (-1)**len(missing)
        * prod(Fraction(p**2 - len(missing) - avoid_ends, p**2) for p in primes)
        for missing in subsets(offsets)
    )
    assert total == direct


def check_finite(start, limit, phase, offsets, witnesses, primes, endpoints=()):
    certificate = [(phase, 4), *[(-i, p**2) for i, p in zip(offsets, witnesses)]]
    forbidden = [
        [(-i, p**2) for i, w in zip(offsets, witnesses) if p < w]
        + [(-i, p**2) for i in endpoints]
        for p in primes
        if p not in witnesses
    ]
    forbidden = [choices for choices in forbidden if choices]
    direct = sum(
        all(
            next((p for p in primes if (n + i) % p**2 == 0), None) == w
            for i, w in zip(offsets, witnesses)
        )
        and all((n + i) % p**2 for p in primes for i in endpoints)
        for n in range(start + (phase - start) % 4, limit + 1, 4)
    )
    partial_sum = 0
    for size in range(len(forbidden) + 1):
        partial_sum += (-1)**size * sum(
            count_class(start, limit, [*certificate, *picked])
            for prime_sets in combinations(forbidden, size)
            for picked in product(*prime_sets)
        )
        assert (partial_sum - direct) * (-1)**size >= 0
    assert partial_sum == direct
    return direct


def main():
    primes = (3, 5, 7, 11, 13)
    model_checks = 0
    for size in range(1, 5):
        for offsets in combinations(range(1, 8), size):
            for endpoints in ((), (0, 8)):
                check_model(offsets, primes, endpoints)
                model_checks += 1

    finite_checks = 0
    represented = 0
    for offsets in ((1, 3), (2, 7), (1, 2, 4)):
        for witnesses in permutations(primes, len(offsets)):
            start = 1 + 13 * finite_checks
            for endpoints in ((), (0, 8)):
                represented += check_finite(
                    start, 350_000, finite_checks % 4, offsets, witnesses, primes, endpoints
                )
                finite_checks += 1
    assert represented > 0
    print(f"{model_checks} exact density identities and {finite_checks} finite CRT counts passed")


if __name__ == "__main__":
    main()
