"""Check the small-span excess table in CONTACTS.md. Run under Python 3."""

from functools import lru_cache
from math import gcd


@lru_cache(None)
def divisors(k):
    """Nontrivial layer indices."""
    return tuple(i for i in range(2, k + 1) if k % i == 0)


@lru_cache(None)
def phi(d):
    return sum(gcd(d, i) == 1 for i in range(1, d))


@lru_cache(None)
def prime_power(k):
    p = divisors(k)[0]
    while k % p == 0:
        k //= p
    return k == 1


def subsets(items):
    for mask in range(1 << len(items)):
        yield tuple(v for i, v in enumerate(items) if (mask >> i) & 1)


@lru_cache(None)
def coprime_pack(items):
    """Maximum size of a pairwise coprime subcollection."""
    if not items:
        return 0
    tail = items[1:]
    reduced = tuple(i for i in tail if gcd(i, items[0]) == 1)
    return max(coprime_pack(tail), 1 + coprime_pack(reduced))


def charges(n, g):
    indices = divisors(g)
    sides = {u: min(2, (n - g) // (g // u))
             for u in (1,) + indices if u < g}
    for labels in subsets(indices):
        # A complete row needs a partner that does not contain its grid.
        # An incomplete label divides no other label.
        if not labels or any(all(c % b == 0 for c in labels) for b in labels):
            continue
        maximal = tuple(b for b in labels if not prime_power(b)
                        and all(c == b or c % b for c in labels))
        for incomplete in subsets(maximal):
            complete = tuple(b for b in labels if b not in incomplete)
            occupied = {d for b in complete for d in divisors(b)}
            occupied.update(d for b in incomplete for d in divisors(b)
                            if prime_power(d))
            occupied.update(d for b in labels for c in labels if b != c
                            for d in divisors(gcd(b, c)))
            # Every occupied layer must have two supporting rows.
            if any(sum(b % d == 0 for b in labels) == 1
                   and all(b % d for b in complete) for d in occupied):
                continue
            options = {(b, u) for b in complete for u in sides
                       if u < b and sides[u]
                       and any(gcd(b, c) == u for c in labels)}
            if any(not any((b, u) in options for u in sides) for b in complete):
                continue

            def excess(a):
                # Distinguish a row of label a. Pay the other rows of
                # that label from their own exterior gap witnesses.
                cost = sum(b != a for b in incomplete)
                cost -= sum(phi(d) for d in occupied if a % d)
                for u, count in sides.items():
                    ratios = tuple(b // u for b in complete
                                   if b != a and (b, u) in options)
                    cost += count * max(0, coprime_pack(ratios) - (a % u != 0))
                return cost

            yield min(excess(a) for a in labels)


def check():
    # For fixed g the permitted charge patterns grow with the span.
    for span, expected in (
        (17, {}),
        (23, {6: 1}),
        (35, {6: 1, 12: 1}),
        (47, {6: 1, 12: 2}),
        (50, {6: 1, 12: 2, 24: 1}),
    ):
        positive = {}
        for g in range(1, span + 1):
            bound = max(charges(span, g), default=0)
            if bound > 0:
                positive[g] = bound
        if positive != expected:
            raise ValueError((span, expected, positive))
        print(span, positive)


if __name__ == "__main__":
    check()
