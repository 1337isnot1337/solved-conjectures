"""Finite cross-checks for the exact forbidden subset sum theorem. Python 3."""

from itertools import combinations_with_replacement
from math import gcd, lcm


def check_residues():
    # The only possible target residues are multiples of gcd(lcm(1,...,q-1),q).
    checked = 0
    for q in range(2, 12):
        step = gcd(lcm(*range(1, q)), q)
        if step == q:
            continue
        targets = set(range(step, q, step))
        predicted = {}
        for u in range(1, q):
            if gcd(u, q) != 1:
                continue
            for i in range(q - 1):
                terms = tuple(sorted([u] * i + [q - u] * (q - 2 - i)))
                predicted.setdefault(terms, set()).add((i + 1) * u % q)
        for length in (q - 2, q - 1):
            for terms in combinations_with_replacement(range(1, q), length):
                sums = {0}
                for v in terms:
                    sums |= {(z + v) % q for z in sums}
                missing = targets - sums
                assert missing == predicted.get(terms, set()) & targets, (q, terms)
                checked += 1
    print(f"Checked {checked} residue multisets for prime powers through 11.")


def maxima(n, t):
    """Search subsets in descending order. Bit j records a subset sum of j."""
    best = -1
    winners = []

    def visit(k, bits, chosen):
        nonlocal best, winners
        if len(chosen) + k < best:
            return
        if k == 0:
            if len(chosen) > best:
                best = len(chosen)
                winners = []
            winners.append(chosen)
            return
        extended = bits | (bits << k)
        if not extended & (1 << t):
            visit(k - 1, extended, chosen + (k,))
        visit(k - 1, bits, chosen)

    visit(n, 1, ())
    return best, winners


def check_examples():
    # Small illustrations only. No effective asymptotic threshold is assumed.
    for n, t, size, count in [(11, 23, 6, 5), (17, 35, 8, 3), (18, 37, 9, 1),
                              (21, 32, 10, 1), (22, 32, 10, 14)]:
        best, winners = maxima(n, t)
        assert (best, len(winners)) == (size, count)
        if t == 37:
            assert winners == [tuple(range(18, 0, -2))]
        print(f"F({n}, {t}) = {best}, maximizing sets = {len(winners)}")


if __name__ == "__main__":
    check_residues()
    check_examples()
