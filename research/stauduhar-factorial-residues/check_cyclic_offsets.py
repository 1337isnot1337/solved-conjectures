"""Exhaust the small cyclic supports used to check the correlation proof."""

from itertools import combinations, product
from math import prod


def check_prime(p):
    factorials = [1]
    for n in range(1, p):
        factorials.append(n * factorials[-1] % p)

    tested = 0
    for order in range(2, min(7, p)):
        if (p - 1) % order:
            continue
        for k in range(1, 4):
            for offsets in combinations(range(p), k):
                for exponents in product(range(1, order), repeat=k):
                    terms = tuple(zip(offsets, exponents))
                    multiplicities = [0] * p
                    for shift in range(1, p):
                        for offset, exponent in terms:
                            multiplicities[(offset + shift) % p] += exponent
                        assert any(m % order for m in multiplicities)
                        tested += 1
                    for n in range(p):
                        direct = prod(
                            pow(factorials[(n+t+1) % p] * pow(factorials[(n+t) % p], -1, p), e, p)
                            for t, e in terms
                        )
                        predicted = prod(pow((n+t+1) % p or -1, e, p) for t, e in terms)
                        assert direct % p == predicted % p
    return tested


if __name__ == "__main__":
    print("Nonpower tests passed:", sum(check_prime(p) for p in (5, 7, 11, 13)))
