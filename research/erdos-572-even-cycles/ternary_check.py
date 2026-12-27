"""Direct field check of the three types of coefficient in ternary.md.

Uses Field from odd_check.py and pairing from dual_check.py. All path values
and products are formed in the indicated extension field.
"""

from functools import lru_cache
from itertools import combinations
from math import comb

from odd_check import Field
from dual_check import pairing


def check(modulus):
    f = Field(3, modulus)
    m, q = f.m, f.q
    mul, add, sub = f.mul, f.add, f.sub
    squares = {mul[x][x] for x in f.F}
    C = next(c for c in f.F if c not in squares)
    paths = []
    for s in range(1, q):
        t = mul[C][f.inv[s]]
        tau = mul[f.neg[t]][f.inv[sub[s][t]]]
        paths.append((s, t, tau))
    power = [[1]*q]
    for _ in range(q-1):
        power.append([mul[power[-1][x]][x] for x in f.F])

    @lru_cache(None)
    def entries(j, r):
        return [add[mul[power[j][tau]][sub[power[r][s]][power[r][t]]]][power[r][t]]
                for s, t, tau in paths]

    @lru_cache(None)
    def product_sum(j, k, r, l):
        return pairing(f, entries(j, r), entries(k, l))

    def moment(X, D, H):
        assert 0 < H < q-1 and H % 2 == 0 and 0 <= 2*D-H < q
        norm = comb(D, H) % 3
        assert norm
        js = [j for j in range(1, X) if comb(X, j) % 3]
        value = 0
        for r in range(1, H):
            w = comb(D, r)*comb(D, H-r) % 3
            if w:
                for j in js:
                    v = product_sum(j, X-j, r, H-r)
                    value = add[value][mul[w][v]]
        return mul[value][f.inv[mul[norm][power[H//2][C]]]]

    counts = [0, 0, 0]
    for b in range(1, m):
        X = 2+2*3**b
        for size in range(1, m):
            for T in combinations(range(m), size):
                if size == 1 and (0 in T or b in T):
                    continue
                H = sum(2*3**i for i in T)
                first = [i for i in T if 0 < i < b]
                last = [i for i in T if i > b]
                both = bool(first and last and 0 not in T and b not in T)
                assert (moment(X, H, H) == 0) == both, (q, b, T)
                counts[0] += 1
                if not both:
                    continue
                i = max(first)
                smaller = sum(2*3**j for j in last)
                assert moment(X, H, smaller) != 0
                counts[1] += 1
                D = H + sum(3**j for j in range(i+1, b+1))
                shifted = H + 3**b - 3**i
                eps = ((3**(b-i)+1)//2) % 2
                J = (-1)**eps if len(first) > 1 else -int(eps == 0)
                predicted = (1+2*(-1)**eps+J) % 3
                assert moment(X, D, shifted) == predicted != 0, (q, b, T)
                counts[2] += 1
    print(f"q={q} first splits {counts[0]}, zero blocks {counts[1]}, "
          f"shifted blocks {counts[2]}")


if __name__ == "__main__":
    check([1, -1, 0, 1])
    check([-1, 1, 0, 0, 1])
    check([1, -1, 0, 0, 0, 1])
