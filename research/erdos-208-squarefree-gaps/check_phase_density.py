"""Check the residual-weight and collision bounds in finite prime models."""

from fractions import Fraction
from itertools import combinations, product
from math import factorial, prod
from random import Random


PRIME_SETS = ((3, 5, 7, 11), (3, 7, 11, 13), (5, 7, 11, 13, 17))


def check_model(primes, occupied, endpoints):
    weights = {p: Fraction(1, p*p) for p in primes}
    subsets = list(combinations(primes, occupied))
    set_weights = [prod(weights[p] for p in chosen) for chosen in subsets]
    symmetric = sum(set_weights)
    residual = sum(
        weight * sum(weights[p] for p in primes if p not in chosen)
        for chosen, weight in zip(subsets, set_weights)
    ) / symmetric
    next_symmetric = sum(
        prod(weights[p] for p in chosen) for chosen in combinations(primes, occupied + 1)
    )
    assert residual == (occupied + 1) * next_symmetric / symmetric

    total_offsets = occupied + endpoints
    phase_weight = factorial(occupied) * symmetric
    predicted_unique = factorial(occupied) * sum(
        weight * prod(1 - total_offsets * weights[p] for p in primes if p not in chosen)
        for chosen, weight in zip(subsets, set_weights)
    )
    all_covered = exactly_once = Fraction(0)
    for outcomes in product(range(total_offsets + 1), repeat=len(primes)):
        # Zero is a non-hit. Interior hits have labels 1 through occupied.
        if set(outcomes) - set(range(occupied + 1)):
            continue
        if any(hit not in outcomes for hit in range(1, occupied + 1)):
            continue
        mass = prod(
            weights[p] if hit else 1 - total_offsets * weights[p]
            for p, hit in zip(primes, outcomes)
        )
        all_covered += mass
        if sum(bool(hit) for hit in outcomes) == occupied:
            exactly_once += mass
    assert exactly_once == predicted_unique
    assert exactly_once <= all_covered <= phase_weight
    assert phase_weight - exactly_once <= total_offsets * residual * phase_weight


def check_stopped_expansion():
    rng = Random(1204)
    pool = (2, 3, 5, 7, 11, 13, 17, 19)
    checks = nonzero_remainders = 0
    for _ in range(48):
        primes = pool[:rng.randrange(3, len(pool) + 1)]
        limit = rng.randrange(2, 150)
        residues = {p: rng.randrange(p * p) for p in primes}
        all_subsets = [group for size in range(len(primes) + 1) for group in combinations(primes, size)]
        retained = [group for group in all_subsets if prod(group) <= limit]
        stopped = [group for group in all_subsets if group and prod(group[:-1]) <= limit < prod(group)]
        for n in range(1, 137):
            hits = {p for p in primes if n % (p * p) == residues[p]}
            prefix = sum((-1)**len(group) for group in retained if hits.issuperset(group))
            remainder = sum(
                (-1)**len(group) for group in stopped
                if hits.issuperset(group) and not any(p > group[-1] for p in hits)
            )
            assert int(not hits) == prefix + remainder
            assert abs(remainder) <= sum(hits.issuperset(group) for group in stopped)
            nonzero_remainders += bool(remainder)
            checks += 1
    assert nonzero_remainders > 0
    return checks


def check_inversion_coefficients():
    values = tuple(Fraction(n, 3) for n in range(-3, 11))
    for a, v in product(values, repeat=2):
        constant = 1 - 2*a
        first = constant - v
        second = first**2 + v + 1
        assert first + v - constant == 0
        assert second + first*(v-constant) + first + 2*a - 2 == 0
    return len(values)**2


def check_changed_weights():
    primes = (5, 7, 11, 13, 17, 19)
    checks = 0
    for size in range(1, len(primes)):
        products = [prod(group) for group in combinations(primes, size)]
        normalizer = sum(Fraction(1, modulus**2) for modulus in products)
        moderate_cutoff = sorted(products)[len(products) // 2]
        for exponent in range(3, 8):
            tilted_weights = [Fraction(1, modulus**exponent) for modulus in products]
            tilted_normalizer = sum(tilted_weights)
            expected_tilt = sum(
                Fraction(1, modulus**2) * Fraction(1, modulus**(exponent-2))
                for modulus in products
            ) / normalizer
            assert expected_tilt == tilted_normalizer / normalizer
            direct_tail = sum(
                Fraction(1, modulus**2) for modulus in products if modulus <= moderate_cutoff
            ) / normalizer
            untilted_tail = sum(
                weight * modulus**(exponent-2)
                for modulus, weight in zip(products, tilted_weights) if modulus <= moderate_cutoff
            ) / tilted_normalizer
            assert direct_tail == expected_tilt * untilted_tail
            count = sum(modulus <= moderate_cutoff for modulus in products)
            untilted_count = sum(
                weight * modulus**exponent
                for modulus, weight in zip(products, tilted_weights) if modulus <= moderate_cutoff
            ) / tilted_normalizer
            assert count == tilted_normalizer * untilted_count
            checks += 1
    return checks


def main():
    count = 0
    for primes in PRIME_SETS:
        for occupied in range(1, len(primes) + 1):
            for endpoints in (0, 1, 2):
                check_model(primes, occupied, endpoints)
                count += 1
    print(f"{count} exact residual-weight and collision bounds passed")
    stopped = check_stopped_expansion()
    coefficients = check_inversion_coefficients()
    print(f"{stopped:,} exact sieve expansions and {coefficients} inversion checks passed")
    print(f"{check_changed_weights()} exact changes of weight passed")


if __name__ == "__main__":
    main()
