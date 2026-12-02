"""Enumerate the joint multiplication image for small permutation automata."""

from itertools import permutations, product
from math import gcd

permutations3 = list(permutations(range(3)))
composition = [
    [permutations3.index(tuple(b[a[i]] for i in range(3))) for b in permutations3]
    for a in permutations3
]


def subgroup(generators):
    seen = {0}
    queue = [0]
    for x in queue:
        for d in generators:
            y = composition[d][x]
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return seen


def pair_image(digits, k):
    B = len(digits)
    carry_action = [0] * k
    for c in range(1, k):
        carry_action[c] = composition[carry_action[c // B]][digits[c % B]]
    queue = [(0, 0, 0)]
    seen = set(queue)
    out = set()
    for c, x, y in queue:
        out.add((x, composition[carry_action[c]][y]))
        for i, d in enumerate(digits):
            cc, e = divmod(c + k * i, B)
            t = cc, composition[d][x], composition[digits[e]][y]
            if t not in seen:
                seen.add(t)
                queue.append(t)
    return out


def expected(digits, k):
    group = subgroup(digits)
    inv = {a: next(b for b in group if composition[a][b] == 0) for a in group}
    B = len(digits)
    generators = []
    for i, a in enumerate(digits):
        for j, d in enumerate(digits):
            c, r = divmod(i + j, B)
            h = composition[composition[a][d]][inv[composition[digits[c]][digits[r]]]]
            generators.extend(composition[composition[g][h]][inv[g]] for g in group)
    normal_subgroup = subgroup(generators)

    def power(x):
        h = 0
        for _ in range(k):
            h = composition[h][x]
        return h

    return {
        (x, y)
        for x in group
        for y in group
        if composition[inv[power(x)]][y] in normal_subgroup
    }


case_count = 0
for B in (2, 3, 4):
    for digits in product(range(6), repeat=B - 1):
        digits = (0,) + digits
        for k in range(B, 2 * B + 6):
            if gcd(k, B * len(subgroup(digits))) != 1:
                continue
            assert pair_image(digits, k) == expected(digits, k), (digits, k)
            case_count += 1
print(case_count, "complete transducer images verified")
