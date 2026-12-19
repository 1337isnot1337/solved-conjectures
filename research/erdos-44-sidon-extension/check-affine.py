"""Exact small-field and rational checks for affine-subspace.md (standard library)."""

from collections import Counter
from fractions import Fraction as F


def constants():
    a = F(1, 5)
    lower = (F(1, 2) - (1 - 3*a)**2) / 3
    mean = 2*a*(1-a)
    variance = 8*a**3/3 - 4*a**4
    assert lower == F(17, 150) and mean == F(8, 25)
    assert variance == F(28, 1875) < F(1, 64)
    gap = lower - (2*a - mean)
    assert gap == F(1, 30) and 1 + mean + 2*a == F(43, 25)
    assert 1 - F(299, 300)**2 < F(1, 150) < F(1, 12)**2
    assert (1 + mean + 2*a)/150 + F(1, 48) < gap
    print("Three-arc lower bound", lower, "gap", gap)


def field(p, m, reduction):
    # In the polynomial basis X^(2m) = reduction, low coefficients first.
    q = p**m
    length = q*q-1
    powers = range(2*m)

    def add(x, y):
        if p == 2:
            return x ^ y
        return sum((x//p**i + y//p**i) % p * p**i for i in powers)

    exp = [1]
    for _ in range(length):
        top, low = divmod(exp[-1]*p, q*q)
        for _ in range(top):
            low = add(low, reduction)
        exp.append(low)
    end = exp.pop()
    assert end == 1 and set(exp) == set(range(1, q*q))
    log = {x: i for i, x in enumerate(exp)}

    def ratio(x, y):
        return exp[(log[x]-log[y]) % length]

    def mul(x, y):
        return exp[(log[x]+log[y]) % length] if x and y else 0

    # Normalize to contain 1. At q=16 just take a plane over the subfield of order 4.
    s0 = 4 if q == 16 else p
    scalars = [0] + exp[::length//(s0-1)]
    spaces = {frozenset(scalars)}
    while len(next(iter(spaces))) < q:
        spaces = {frozenset(add(x, mul(c, w)) for x in sub for c in scalars)
                  for sub in spaces for w in exp if w not in sub}
    records = Counter()
    for v in spaces:
        d = {ratio(x, y) for x in v-{0} for y in v-{0}}
        k = {t for t in v if all(mul(t, x) in v for x in v)}
        s = len(k)
        assert len(d) >= q*q//s-1
        if s == q:
            continue
        if s == 2:
            domain = d-{1}
            assert {1 ^ r for r in domain} == domain
            assert {ratio(r, 1 ^ r) for r in domain} == domain
        cosets = {frozenset(add(x, u) for x in v) for u in exp if u not in v}
        for w in cosets:
            records[s] += 1
            counts = Counter(ratio(x, y) for x in w for y in w if x != y)
            assert all(counts[r] % s == 0 if r in d else counts[r] == 1
                       for r in exp[1:])
            assert sum(counts[r] for r in d) == len(d)-q+1
            for x in w:
                for y in w-{x}:
                    step = add(y, mul(p-1, x))
                    assert all((ratio(x, add(x, mul(c, step))) in d)
                               == (ratio(x, y) in d) for c in k-{0})
            if s != 2:
                continue
            # Greedily retain an integer Sidon subset at each cut. Test (6)'s
            # finite counting step without assuming modular uniqueness.
            logs = sorted(log[x] for x in w)
            for cut in logs:
                kept, diffs = [], set()
                for z in sorted((t-cut) % length for t in logs):
                    new = {z-b for b in kept}
                    if new.isdisjoint(diffs):
                        kept.append(z)
                        diffs.update(new)
                assert len(diffs) == len(kept)*(len(kept)-1)//2
                for i in range(1, (length+4)//5):
                    r = exp[i]
                    short, long = int(i in diffs), int(length-i in diffs)
                    lost = counts[r] - short - long
                    assert lost >= 0 and int(r in d) <= 1-short+long+lost
    print("q =", q, "non-line cosets by stabilizer order", dict(records))


if __name__ == "__main__":
    constants()
    for args in [(2, 2, 3), (2, 3, 3), (3, 2, 7), (2, 4, 29)]:
        field(*args)
