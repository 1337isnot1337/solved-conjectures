"""Small exhaustive checks for scales.md. No third-party packages required."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product


def subsets(domain):
    for n in range(len(domain) + 1):
        yield from (set(s) for s in combinations(domain, n))


def sums(left, right, modulus=None):
    pairs = (x + y for x in left for y in right)
    if modulus is None:
        return Counter(pairs)
    return Counter(s % modulus for s in pairs)


def maximum(counts):
    return max(counts.values(), default=0)


def transfers():
    cases = mixed = 0
    carries = [0, 0]
    for low in range(2, 6):
        for u in subsets(range(low)):
            cyclic = sums(u, u, low)
            if len(cyclic) != low:
                continue
            for high in subsets(range(1, 5)):
                if not high:
                    continue
                block = {a + low * b for a, b in product(u, high)}
                test = sums(block, block)
                raw = sums(u, u)
                top = sums(high, high)
                assert maximum(test) <= maximum(cyclic) * maximum(top)
                for n in range(10 * low):
                    q, r = divmod(n, low)
                    terms = [raw[r + low * bit] * top[q - bit] for bit in (0, 1)]
                    assert test[n] == sum(terms)
                    if top[q] and top[q - 1]:
                        assert test[n] > 0
                    for bit in (0, 1):
                        carries[bit] += int(terms[bit] > 0)
                for past in subsets(range(low)):
                    assert maximum(sums(past, block)) <= maximum(sums(past, u, low))
                    mixed += 1
                cases += 1
    assert min(carries) > 0
    return cases, mixed, carries


def exponents():
    depth = 4
    for i, k, e in [(4, 3, 8), (7, 1, 7), (8, 1, 6), (9, 2, 4), (11, 2, 2)]:
        assert i == depth
        assert i == 4 or (e >= 1 and 4 * i + 3 * e >= 48)
        depth += k
        assert 16 - depth == e + 1
    assert depth == 13 and 4 * depth > 48
    assert F(1024, 4 * 6) > 32
    packets = 0
    for d in range(1, 11):
        delta = F(1, 2**d)
        assert (1 - delta) / 2 < F(1, 2) - delta / 32
        for m in range(1, 4096):
            if m.bit_count() > d:
                continue
            scale = 1 << (m.bit_length() - 1)
            assert m - scale <= scale * (1 - 2 * delta)
            assert (m - scale).bit_count() <= d - 1
            assert m <= 2 * scale * (1 - delta)
            packets += 1
    for k in range(1, 501):
        for i in range(1, k + 1):
            assert 16 * (i - 1) * k + 15 * k <= 16 * i * k - i
    return packets


if __name__ == "__main__":
    own, mixed, carry = transfers()
    print(f"{own} self tests, {mixed} mixed tests, nonempty carry terms {carry}")
    print(f"{exponents()} sparse exponent checks, linear bound checked through K=500")
