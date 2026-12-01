"""Check the residual-weight and collision bounds in finite prime models."""

from fractions import Fraction
from itertools import combinations, product
from math import factorial, prod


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


def main():
    count = 0
    for primes in PRIME_SETS:
        for occupied in range(1, len(primes) + 1):
            for endpoints in (0, 1, 2):
                check_model(primes, occupied, endpoints)
                count += 1
    print(f"{count} exact residual-weight and collision bounds passed")


if __name__ == "__main__":
    main()
