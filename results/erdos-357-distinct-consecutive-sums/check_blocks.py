"""Finite arithmetic checks for all-scales.md and windows.md. No external packages."""

from collections import Counter
from decimal import Decimal
from itertools import combinations, permutations, product
from math import ceil


def block_code(b):
    length = ceil(10 * Decimal(b).ln())
    power = 1 << (100*length - 1).bit_length()
    a = ((-1)**b * (b//2)) % power
    while a % 3 != b % 2:
        a += power
    return length, 3*power, a


def check_codes():
    indices = set(range(200, 300))
    # Include entire windows straddling several modulus changes.
    for exponent in (13, 14):
        threshold = int((Decimal((1 << exponent)//100)/10).exp())
        indices.update(range(threshold - 1, threshold + 14))
    count = changed = 0
    cache = {}
    for b in sorted(indices):
        length = block_code(b)[0]
        for i in range(b-length, b+1):
            if i not in cache:
                cache[i] = block_code(i)
        modulus = cache[b-length][1]
        assert all(cache[i][1] % modulus == 0 for i in range(b-length, b+1))
        changed += cache[b][1] != modulus
        target = (cache[b][2] - cache[b-1][2]) % modulus
        for i in range(b-length, b):
            for j in range(i, b):
                assert (cache[j][2]-cache[i][2]) % modulus != target
                count += 1
    assert changed
    return len(indices), changed, count


def check_slopes():
    # Multiply the bump coefficients by P^5 to avoid real arithmetic.
    count = 0
    for p in range(2, 36):
        for v in range(-(p//2), p//2 + 1):
            for step in range(1, 4*p + 1):
                w = v + step
                a = max(p*p - v*v, 0)**2
                b = max(p*p - w*w, 0)**2
                c0, c1 = p*(a-b), v*a-w*b
                assert p*c1 - w*c0 == -p*step*a
                assert 88*max(abs(c0), abs(c1)) >= 9*step*p**4
                count += 1
    return count


def overlaps(a):
    differences = [x-y for x, y in permutations(a, 2)]
    assert len(set(differences)) == len(differences)
    return Counter(x-y for x, y in permutations(differences, 2))


def check_thinning():
    # Compare the bound on every matching to enumeration for a small instance.
    old = (0, 1, 3, 7)
    lists = ((14, 15), (25, 26), (41, 42), (61, 62))
    before = overlaps(old)
    valid = discarded = 0
    for choice in product(*lists):
        a = old + choice
        if len({y-x for x, y in combinations(a, 2)}) != len(a)*(len(a)-1)//2:
            discarded += 1
            continue
        valid += 1
        actual = overlaps(a)
        fresh = Counter()
        repeat = Counter()
        for w, x, y, z in product(a, repeat=4):
            shift = w - x - y + z
            if not shift or w == x or y == z or max(w, x, y, z) <= old[-1]:
                continue
            bucket = fresh if len({w, x, y, z}) == 4 else repeat
            bucket[shift] += 1
        assert actual == before + fresh + repeat
        assert max(repeat.values()) <= 12*len(a)
    assert valid and discarded

    # Evaluate the third moment of a fixed shift by two different sums.
    # A pattern uses one value per participating new position.
    supports = Counter()
    universe = tuple(x for row in lists for x in row)
    index = {x: i for i, row in enumerate(lists) for x in row}
    for w, x, y, z in permutations(old + universe, 4):
        values = [u for u in (w, x, y, z) if u in index]
        if values and len({index[u] for u in values}) == len(values):
            supports[w-x-y+z, frozenset(values)] += 1
    total = trials = 0
    for h in (1, 2, 3, 4, 7, 11, 13):
        weights = [(s, n) for (v, s), n in supports.items() if v == h]
        masks = [frozenset(c) for r in range(len(universe)+1)
                 for c in combinations(universe, r)]
        direct = sum(sum(n for s, n in weights if s <= kept)**3 for kept in masks)
        via_patterns = sum(n*m*k*2**(len(universe)-len(s | t | u))
                           for (s, n), (t, m), (u, k) in product(weights, repeat=3))
        assert direct == via_patterns
        total += direct
        trials += len(masks)
    assert total
    return valid, discarded, trials, total


if __name__ == "__main__":
    print("windows, modulus changes, comparisons", check_codes())
    print("coefficient pairs", check_slopes())
    print("valid, discarded, masks with shift, scaled moments", check_thinning())
