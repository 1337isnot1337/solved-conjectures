"""Check pair compatibility and the finite Bonferroni count on small prime sets."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from random import Random

from check_finite_range_density import count_class, crt, subsets


PRIMES = (3, 5, 7)


def exclusions(assignment, prime, shift):
    return {(-offset - shift) % prime**2 for witness, offset in assignment.items() if prime < witness}


def least_assignment(n, phase, assignment):
    return n % 4 == phase and all(
        next((p for p in PRIMES if (n + offset) % p**2 == 0), None) == witness
        for witness, offset in assignment.items()
    )


def check_pair(left_phase, right_phase, left, right):
    shared = [((left[p] - right[p]) % p**2, p**2) for p in left.keys() & right.keys()]
    shift_residue, shared_modulus = crt([(right_phase - left_phase, 4), *shared])
    union = left.keys() | right.keys()
    unassigned = [p for p in PRIMES if p not in union]
    period = 4 * prod(p**2 for p in PRIMES)

    def constraints(k):
        assigned = {p: (-offset - k) % p**2 for p, offset in right.items()}
        assigned.update({p: -offset % p**2 for p, offset in left.items()})
        forbidden = {
            p: (exclusions(left, p, 0) if p not in left else set())
            | (exclusions(right, p, k) if p not in right else set())
            for p in PRIMES
        }
        if any(assigned[p] in forbidden[p] for p in union):
            return None
        return assigned, forbidden

    counts = []
    for phase, assignment in ((left_phase, left), (right_phase, right)):
        counts.append(sum(least_assignment(n, phase, assignment) for n in range(period)))
    full_count = 0
    for k in range(shift_residue, period, shared_modulus):
        case = constraints(k)
        if case is not None:
            _, forbidden = case
            full_count += prod(p**2 - len(forbidden[p]) for p in unassigned)
    assert full_count == prod(counts)

    first, last, shift_limit = 31, 5000, 211
    left_starts = [n for n in range(first, last + 1) if least_assignment(n, left_phase, left)]
    finite_total = 0
    for k in range(6, shift_limit + 1):
        direct = sum(least_assignment(n + k, right_phase, right) for n in left_starts)
        if k % shared_modulus != shift_residue:
            assert direct == 0
            continue
        case = constraints(k)
        if case is None:
            assert direct == 0
            continue
        assigned, forbidden = case
        base = [(left_phase, 4), *[(residue, p**2) for p, residue in assigned.items()]]
        partial = 0
        for picked in subsets(unassigned):
            terms = sum(
                count_class(first, last, [*base, *extra])
                for extra in product(*[[(r, p**2) for r in forbidden[p]] for p in picked])
            )
            partial += (-1)**len(picked) * terms
        assert partial == direct
        finite_total += direct
    return finite_total, shift_limit - 5


def check_overlap_moment():
    primes = (3, 5, 7, 11, 13, 17, 19, 23)
    weights = [
        {frozenset(group): Fraction(1, prod(p**2 for p in group)) for group in combinations(primes, size)}
        for size in range(len(primes) + 1)
    ]
    symmetric = [sum(layer.values()) for layer in weights]

    def moment(m, n):
        return sum(
            left_weight * right_weight * prod(p**2 for p in left & right)
            for left, left_weight in weights[m].items()
            for right, right_weight in weights[n].items()
        ) / (symmetric[m] * symmetric[n])

    sizes = range(1, len(primes) // 2 + 1)
    diagonal = {}
    for m in sizes:
        numerator = sum(
            factorial(m+j) // (factorial(m-j) * factorial(j)**2) * symmetric[m+j]
            for j in range(m+1)
        )
        diagonal[m] = moment(m, m)
        assert diagonal[m] == numerator / symmetric[m]**2
    for m, n in combinations(sizes, 2):
        mixed = moment(m, n)
        assert mixed**2 <= diagonal[m] * diagonal[n]
        assert mixed >= comb(n, m) / symmetric[m]
    print(f"{len(sizes)} exact moment formulas and {comb(len(sizes), 2)} mixed moment bounds passed")


def check_partial_assignments():
    left_primes = (3, 5, 7, 11)
    left_offsets = dict(zip(left_primes, (1, 2, 4, 5)))
    models = (
        (left_primes, (1, 3, 4, 5)),
        ((3, 5, 7, 13), (1, 2, 3, 5)),
        ((3, 7, 11), (2, 3, 5)),
    )
    checks = represented = 0
    for right_primes, right_offsets in models:
        shared = tuple(p for p in right_primes if p in left_offsets)
        for fixed in subsets(shared):
            projection_modulus = 4 * prod(p*p for p in fixed)
            remaining = len(shared) - len(fixed)
            for phase_difference in range(4):
                for shift_limit in (82, 231, 5000, 26000):
                    exact = sum(
                        count_class(1, shift_limit, [
                            (phase_difference, 4),
                            *[(left_offsets[p] - offset, p*p)
                              for p, offset in zip(right_primes, permuted) if p in left_offsets],
                        ])
                        for permuted in permutations(right_offsets)
                    )
                    average = Fraction(exact, factorial(len(right_offsets)))
                    upper = (Fraction(shift_limit, projection_modulus) + 1) / factorial(remaining)
                    assert average <= upper
                    represented += exact
                    checks += 1
    assert represented > 0
    print(f"{checks} exact shared-offset assignment bounds passed")


def check_modulus_ratios():
    rng = Random(208)
    checks = 0
    for _ in range(160):
        left, right = (rng.randint(2, 50) for _ in range(2))
        p = rng.choice((7, 11, 13))
        left_residue, right_residue = rng.randrange(left), rng.randrange(right)
        start, stop = rng.randrange(1, 20), rng.randrange(220, 500)
        shift_limit = rng.randrange(1, 140)
        for left_modulus, right_modulus in ((left, right), (left*p*p, right), (left, right*p*p)):
            base, remainder = divmod(shift_limit, right_modulus)
            predicted = sum(
                base + (1 <= (right_residue - n) % right_modulus <= remainder)
                for n in range(start + (left_residue - start) % left_modulus, stop + 1, left_modulus)
            )
            direct = sum(
                (n+k-right_residue) % right_modulus == 0
                for n in range(start, stop + 1)
                if (n - left_residue) % left_modulus == 0
                for k in range(1, shift_limit + 1)
            )
            assert predicted == direct
            checks += 1
        h = rng.randrange(1, 100)
        phase = Fraction(h*left, right)
        divided = (phase / p**2) % 1
        original = phase % 1
        assert min(divided, 1-divided) * p**2 >= min(original, 1-original)
    print(f"{checks} exact modular progression counts passed")


def main():
    cases = (
        (0, 1, {3: 1}, {5: 2, 7: 1}),
        (2, 1, {3: 2, 5: 1}, {3: 3, 7: 2}),
        (1, 2, {5: 1, 7: 2}, {5: 3}),
        (1, 0, {5: 2, 7: 4}, {5: 4, 7: 1}),
        (0, 0, {7: 1}, {7: 3}),
        (0, 2, {3: 1, 5: 2, 7: 3}, {3: 3, 5: 1, 7: 2}),
    )
    actual_pairs = finite_checks = 0
    for case in cases:
        found, checks = check_pair(*case)
        actual_pairs += found
        finite_checks += checks
    assert actual_pairs > 0
    print(f"{len(cases)} complete-period identities and {finite_checks:,} finite shift counts passed")
    check_overlap_moment()
    check_partial_assignments()
    check_modulus_ratios()


if __name__ == "__main__":
    main()
