"""Compare the primitive prime-power density formula to integer enumeration."""

from collections import Counter
from fractions import Fraction


def convolve(left, right, modulus):
    result = Counter()
    for x, a in left.items():
        for y, b in right.items():
            result[(x + y) % modulus] += a * b
    return result


def total_counts(histogram, arity, modulus):
    total = {0: 1}
    for _ in range(arity):
        total = convolve(total, histogram, modulus)
    return total


def local_coefficients(prime, degree, max_power):
    arity = degree + 1
    coefficients = {0: 1 - Fraction(1, prime ** arity)}
    complete = {}
    for h in range(1, max_power + 1):
        imprimitive = Fraction(complete.get(h - degree - 1, 1), prime)
        unit_part = 0 if h % degree == 1 else Fraction(
            prime - 1, prime ** (1 + (h + degree - 1) // degree)
        )
        complete[h] = imprimitive + unit_part
        coefficients[h] = complete[h] ** arity - imprimitive ** arity
    return coefficients


def ramanujan(prime, h, target):
    power = prime ** h
    if target % power == 0:
        return power - power // prime
    if target % (power // prime) == 0:
        return -(power // prime)
    return 0


def main():
    cases = residues = 0
    for degree in range(2, 9):
        arity = degree + 1
        for prime in (2, 3, 5, 7, 11):
            h = 1
            while (modulus := prime ** h) <= 160:
                all_pairs, nonunit_first = Counter(), Counter()
                for u in range(modulus):
                    core = pow(u, degree + 1, modulus)
                    for v in range(modulus):
                        residue = core * pow(v, degree, modulus) % modulus
                        all_pairs[residue] += 1
                        if u % prime == 0:
                            nonunit_first[residue] += 1
                all_counts = total_counts(all_pairs, arity, modulus)
                bad_counts = total_counts(nonunit_first, arity, modulus)
                factors = local_coefficients(prime, degree, h)
                for n in range(modulus):
                    expected = factors[0] + sum(
                        ramanujan(prime, j, n) * factors[j] for j in range(1, h + 1)
                    )
                    assert expected * modulus ** (2 * arity - 1) == all_counts[n] - bad_counts[n]
                    assert expected > 0
                cases += 1
                residues += modulus
                h += 1
    print(f"Matched exact primitive counts for {residues} targets "
          f"in {cases} degree and prime-power pairs.")


if __name__ == "__main__":
    main()
