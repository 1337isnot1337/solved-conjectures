"""Field checks for the all-orders ternary argument. Run without -O.

Use the field operations in odd_check.py and the direct pairing in
dual_check.py. We form both path lists element by element. No binomial
sum formula or digit transition matrix is used to evaluate a moment.
"""

from functools import lru_cache
from itertools import combinations
from math import comb

from dual_check import pairing
from odd_check import Field


def check(modulus):
    f = Field(3, modulus)
    q, m, add, mul, sub = f.q, f.m, f.add, f.mul, f.sub
    places = set(range(m))
    squares = {mul[x][x] for x in f.F}
    c = next(t for t in f.F if t not in squares)
    path = []
    for v in range(1, q):
        t = mul[c][f.inv[v]]
        tau = mul[f.neg[t]][f.inv[sub[v][t]]]
        path.append((v, t, tau))
    power = [[1]*q]
    for _ in range(q-1):
        power.append([mul[power[-1][x]][x] for x in f.F])

    @lru_cache(5000)
    def entries(j, r):
        return [add[power[r][t]][mul[power[j][a]][sub[power[r][v]][power[r][t]]]]
                for v, t, a in path]

    @lru_cache(100000)
    def pair(j, k, r, l):
        return pairing(f, entries(j, r), entries(k, l))

    def mask(S):
        return sum(2*3**i for i in S)

    def moment(N, K, D, H, scale=1):
        assert 0 <= 2*N-K < q and 1 < K < q
        assert 0 <= 2*D-H < q and 1 < H < q and H % 2 == 0
        js = [(j, comb(N, j)*comb(N, K-j) % 3) for j in range(1, K)]
        js = [(j, a) for j, a in js if a]
        value = 0
        for r in range(1, H):
            b = comb(D, r)*comb(D, H-r) % 3
            if b:
                for j, a in js:
                    v = pair(j, K-j, r, H-r)
                    value = add[value][mul[a*b % 3][v]]
        return mul[value][f.inv[mul[scale][power[H//2][c]]]]

    def gaps(S, T):
        group = {}
        for x in sorted(T-S):
            end = min((s for s in S if s > x), default=0)
            group.setdefault(end, []).append(x)
        return group

    counts = [0]*5

    def test(S, T):
        s, w, t = len(S), len(S & T), len(T-S)
        group = gaps(S, T)
        g = len(group)
        R = 0 if group.keys() & T else (-1)**g
        X, H = mask(S), mask(T)
        value = moment(X, X, H, H)
        if not w:
            allowed = g % 2 == 0
        elif S <= T:
            allowed = s % 2 == 1
        elif T < S:
            allowed = w % 2 == 0
        else:
            allowed = R == w % 2
        assert (value == 0) == allowed, (q, S, T, value, R)
        counts[0] += 1
        if not allowed:
            return
        for end, gap in group.items():
            if not end:
                continue
            if not w:
                predicted = -2-4+2-int(len(gap) == 1)
                shifts = gap[:1]
                index = 1
            elif w < s and R == 0:
                predicted = -2*(1 if t == 1 else -1)
                shifts = gap
                index = 2
            else:
                continue
            for i in shifts:
                P = 3**i
                z = moment(X+P, X+2*P, H, H)
                assert z == predicted % 3 != 0, (q, S, T, i, z, predicted)
                counts[index] += 1
        if S <= T:
            if len(places-T) < 2:
                return
            shifts = sorted(places-T)[:2]
        else:
            if not w:
                return
            shifts = [i for i in places-T if i not in S or len(S-T) >= 2][:1]
        if shifts:
            P = sum(3**i for i in shifts)
            assert moment(X, X, H+P, H+2*P) != 0, (q, S, T, shifts)
            counts[3] += 1

    if m == 5:
        for b, d in combinations(range(1, m-1), 2):
            S = {0, b, d}
            for a in range(1, m):
                for T in combinations(range(m), a):
                    test(S, set(T))
        for S, j in [({0, 1, 2}, 1), ({0, 1, 2}, 3), ({0, 1, 2}, 4),
                     ({0, 1, 3}, 2), ({0, 2, 3}, 4)]:
            X = mask(S)
            D = q-1-3**j
            a, b = (moment(X, X, D, q-1-(8-v)*3**(j-1), 2)
                    for v in (4, 6))
            assert a != b, (q, S, j, a, b)
            counts[4] += 1
    else:
        assert m == 6
        for S, T in [({0, 3, 4}, {1, 2, 5}), ({0, 2, 4}, {1, 3}),
                     ({0, 3, 4}, {1, 2, 3, 4, 5}), ({0, 2, 3}, {1, 2, 3}),
                     ({0, 2, 4}, {1, 2, 4}), ({0, 2, 3, 4}, {1, 2, 3}),
                     ({0, 1, 3, 4}, {2, 3, 4, 5})]:
            test(S, T)
    print(f"q={q} first {counts[0]}, forced point disjoint {counts[1]}, "
          f"forced point partial {counts[2]}, forced direction {counts[3]}, "
          f"adjacent digits {counts[4]}", flush=True)


if __name__ == "__main__":
    check([1, -1, 0, 0, 0, 1])
    check([2, 1, 0, 0, 0, 0, 1])
