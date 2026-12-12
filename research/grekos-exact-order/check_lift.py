#!/usr/bin/env python3
"""Small exact checks of the block decoding and the separating bit samples."""
from itertools import combinations, combinations_with_replacement, product
from math import isqrt


def moments(a, b):
    s = tuple(x+y for x, y in zip(a, b))
    m = tuple(tuple(x*r+y*t for r, t in zip(a, b)) for x, y in zip(a, b))
    return s, m


def decode(s, m, p):
    delta = [2*m[i][i]-x*x for i, x in enumerate(s)]
    if p is None:
        assert all(d == 0 for d in delta)
        return (tuple(x//2 for x in s),)*2
    z = isqrt(delta[p])
    assert z*z == delta[p] and z > 0
    w = tuple((x+(2*m[i][p]-x*s[p])//z)//2 for i, x in enumerate(s))
    return w, tuple(x-y for x, y in zip(s, w))


def check_words():
    seen = set()
    pivots = 0
    for a, b in combinations_with_replacement(product(range(4), repeat=3), 2):
        s, m = moments(a, b)
        assert (s, m) not in seen
        seen.add((s, m))
        for p in [j for j in range(len(a)) if a[j] != b[j]] or [None]:
            x, y = decode(s, m, p)
            assert sorted((x, y)) == [a, b]
            if p is not None:
                assert x[p] > y[p]
            pivots += 1
    return len(seen), pivots


def check_selections():
    # All lists of up to five distinct (row version, slot) pairs for a
    # three-slot row and eight versions. Repetitions do not change avoidance.
    labels = list(product(range(8), range(3)))
    separated = 0
    for size in range(1, 6):
        for occurrences in combinations(labels, size):
            used = {}
            for ver, slot in occurrences:
                used.setdefault(ver, set()).add(slot)
            if any(len(slots) == 3 for slots in used.values()):
                continue
            tests = {(v ^ w).bit_length()-1 for v, w in combinations(used, 2)}
            assert len(tests) <= 10
            def signature(v):
                return tuple(v >> i & 1 for i in sorted(tests))
            table = {signature(v): min(set(range(3))-slots) for v, slots in used.items()}
            assert len(table) == len(used)
            assert all(table[signature(v)] != j for v, j in occurrences)
            separated += 1
    return separated


if __name__ == '__main__':
    pairs, orientations = check_words()
    print(pairs, "word pairs,", orientations, "decodings,", check_selections(),
          "separated lists")
