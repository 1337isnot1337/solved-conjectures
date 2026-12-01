"""Finite arithmetic checks for local-form.md and uniform-count.md."""

from collections import Counter
from math import isqrt


def primes_through(limit):
    return [
        n for n in range(2, limit + 1)
        if all(n % p for p in range(2, isqrt(n) + 1))
    ]


def valuation(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def nonempty_subset_residues(weights, modulus):
    residues = set()
    for weight in weights:
        residues |= {(a + weight) % modulus for a in residues} | {weight % modulus}
    return residues


def odd_weights(count):
    weights = [1]
    total = 1
    for _ in range(count - 1):
        weight = total if total % 2 else total + 1
        weights.append(weight)
        total += weight
    return weights


def cubic_counts(modulus):
    cubes = Counter(pow(x, 3, modulus) for x in range(modulus))
    pairs = [0] * modulus
    for a, count_a in cubes.items():
        for b, count_b in cubes.items():
            pairs[(a + b) % modulus] += count_a * count_b
    return [
        sum(count * pairs[(target - a) % modulus] for a, count in enumerate(pairs))
        for target in range(modulus)
    ]


def main():
    ramified = 0
    for degree in range(3, 81):
        for prime in primes_through(degree):
            exponent = valuation(degree, prime)
            if not exponent:
                continue
            modulus = prime ** (exponent + (2 if prime == 2 else 1))
            weights = odd_weights(degree + 1) if prime == 2 else [
                pow(2, i, modulus) for i in range(degree + 1)
            ]
            assert len(nonempty_subset_residues(weights, modulus)) == modulus
            ramified += 1

    cubic_targets = 0
    for prime in primes_through(251):
        counts = cubic_counts(prime)
        assert sum(counts) == prime ** 4
        assert counts[0] >= prime ** 3
        if prime != 3:
            for count in counts[1:]:
                # Equivalent to |N - p^3| <= 16p + 32p sqrt(p).
                excess = max(0, abs(count - prime ** 3) - 16 * prime)
                assert excess ** 2 <= 1024 * prime ** 3
            for degree in (1, 2):
                if degree == 2 and prime > 13:
                    break
                power = prime ** degree
                lifted = counts if degree == 1 else cubic_counts(power)
                factor = prime ** (3 * (degree - 1))
                for a, count in enumerate(lifted):
                    primitive = counts[a % prime] - int(a % prime == 0)
                    assert count >= factor * primitive
        cubic_targets += prime
    for modulus in (9, 27, 81):
        assert min(cubic_counts(modulus)) > 0
    print(f"{ramified} ramified degree-prime pairs and {cubic_targets} "
          "prime-field cubic targets passed, including cubic lifting checks.")


if __name__ == "__main__":
    main()
