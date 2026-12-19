"""Exact finite tests of the conditioning and residue steps in dec-density.md.

This is a check of the finite identities, not of any limiting theorem.
Run with Python 3.12 or later. No third-party packages are used.
"""

from itertools import product
from math import isqrt, prod


def require(condition):
    if not condition:
        raise AssertionError("Finite conditioning check failed")


def primes(limit):
    return [q for q in range(2, limit + 1) if all(q % d for d in range(2, isqrt(q) + 1))]


def check_extensions(k, x, y):
    """Use additive exponents modulo k. Bit i denotes one entire extension."""
    require(y**2 > x + 2 and y >= 2)
    ps = primes(x + 2)
    small = [p for p in ps if p <= y]
    large = [p for p in ps if p > y]
    count = k ** len(large)
    universe = (1 << count) - 1
    masks = {p: [0] * k for p in large}
    for i, labels in enumerate(product(range(k), repeat=len(large))):
        for p, value in zip(large, labels, strict=True):
            masks[p][value] |= 1 << i
    big = [0] * (x + 3)
    for q in large:
        for t in range(q, x + 3, q):
            require(not big[t] and t % (q * q))
            big[t] = q
    avoiding = pairs = multi = 0
    sizes = set()
    for labels in product(range(k), repeat=len(small)):
        # Compute all entry events by factoring the small part of each integer.
        ones = [0] * (x + 3)
        for t in range(1, x + 3):
            a, total = t, 0
            for p, value in zip(small, labels, strict=True):
                while a % p == 0:
                    total += value
                    a //= p
            require(a == (big[t] or 1))
            if a == 1:
                ones[t] = universe if total % k == 0 else 0
            else:
                ones[t] = masks[a][-total % k]
        runs = {n: ones[n] & ones[n + 1] & ones[n + 2] for n in range(1, x + 1)}
        bad = universe
        for event in runs.values():
            bad &= ~event
        if not bad:
            continue
        avoiding += bad.bit_count()
        witness = bad & -bad
        selected, used, failed = [], set(), universe
        for n, event in runs.items():
            if not (ones[n] & witness and big[n + 1] and big[n + 2]):
                continue
            qs = {q for q in big[n : n + 3] if q}
            require(len(qs) == 2 + bool(big[n]))
            if not qs.isdisjoint(used):
                continue
            used.update(qs)
            selected.append(len(qs))
            sizes.add(len(qs))
            failed &= ~event
            require(event.bit_count() * k ** len(qs) == count)
        require(not (bad & ~failed))
        require(failed.bit_count() * k ** len(used) == count * prod(k**s - 1 for s in selected))
        if selected:
            pairs += 1
        if len(selected) > 1:
            multi += 1
    require(avoiding and pairs)
    print(f"k={k} X={x} Y={y} assignments={k ** len(ps)} avoiding={avoiding} "
          f"small choices with selection={pairs} with multiple selections={multi}")
    return sizes, multi


def check_residues():
    """Compare the Frobenius test to direct powering and multiplication of labels."""
    tests = 0
    for k in (3, 5, 7):
        for p in primes(5000):
            if p <= 42:
                continue
            powers = {pow(a, k, p) for a in range(1, p)}
            if (p - 1) % k:
                require(len(powers) == p - 1)
                continue
            labels = {q: pow(q, (p - 1) // k, p) for q in primes(41)}
            for t in range(1, 42):
                n, label = t, 1
                for q, value in labels.items():
                    while n % q == 0:
                        label = label * value % p
                        n //= q
                require(n == 1 and (t in powers) == (label == 1))
                tests += 1
    print(f"prime residue tests={tests}")


if __name__ == "__main__":
    checks = [check_extensions(3, 39, 7), check_extensions(5, 21, 5)]
    require(set.union(*(s for s, _ in checks)) == {2, 3})
    require(sum(m for _, m in checks) > 0)
    check_residues()
