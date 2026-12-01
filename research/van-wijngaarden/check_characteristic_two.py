"""Verify the finite elimination of prime labels through 1000 in characteristic two."""
from collections import Counter
from functools import cache
from pathlib import Path


@cache
def factors(n):
    result = []
    divisor = 2
    while divisor * divisor <= n:
        while n % divisor == 0:
            result.append(divisor)
            n //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if n > 1:
        result.append(n)
    return tuple(result)


def is_prime(n):
    return n >= 2 and factors(n) == (n,)


BOUND = 1000


@cache
def expand_prime(prime):
    if prime <= BOUND:
        return frozenset({(prime, 0)})
    # Replacing r(prime) by alpha^{-1} r(prime + 1) adds one to depth.
    return frozenset((seed, depth + 1) for seed, depth in expand(prime + 1))


def expand(n):
    terms = set()
    for prime, exponent in Counter(factors(n)).items():
        if exponent % 2:
            terms.symmetric_difference_update(expand_prime(prime))
    return terms


def main():
    delimited = Path(__file__).with_name("characteristic-two-witnesses.txt")
    eliminated = set()
    for line in delimited.read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        seed, witness, depth = map(int, line.split())
        if seed in eliminated or not is_prime(seed) or seed > BOUND:
            raise ValueError(f"invalid seed {seed}")
        if witness <= BOUND or not is_prime(witness):
            raise ValueError(f"invalid witness {witness}")
        remaining = {term for term in expand(witness**2 + witness + 1)
                     if term[0] not in eliminated}
        if remaining != {(seed, depth)}:
            raise ValueError(f"witness {witness} leaves {remaining}")
        eliminated.add(seed)
    if eliminated != {p for p in range(2, BOUND + 1) if is_prime(p)}:
        raise ValueError("incomplete prime elimination")
    print(f"Verified {len(eliminated)} prime eliminations through {BOUND}.")


if __name__ == "__main__":
    main()
