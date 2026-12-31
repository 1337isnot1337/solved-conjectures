"""Check the two-exchange certificate using explicit graphs and exact prices."""

import re
import sys
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

HERE = Path(__file__).resolve().parent
V = range(34)
COL = range(33)


def integers(s):
    return tuple(map(int, re.findall(r"\d+", s)))


def table(s):
    entries = re.findall(r"^  \| +(\d+) => 0x([0-9a-f]+)$", s, re.M)
    assert len(set(i for i, _ in entries)) == len(entries)
    return {int(i): int(z, 16) for i, z in entries}


def original():
    encoded = table((HERE / "WildExchangeExample.lean").read_text().split("private def partner")[0])
    assert sorted(encoded) == list(COL)
    M = [tuple((encoded[c] >> (6*x)) % 64 for x in V) for c in COL]
    for x in V:
        assert set(m[x] for m in M) == set(V) - {x}
        assert all(m[m[x]] == x for m in M)
    return M


def read_data():
    s = (HERE / "WildSwitchData.lean").read_text()
    order = integers(re.search(r"toFun v := \[([\d, ]+)\]", s)[1])
    assert sorted(order) == list(V) and order[-1] == 33
    base = [order.index(x) // 3 for x in V]
    tickets = re.findall(r"\(([\d,]+)\)", s.split("private def rows")[1].split("private def ticket")[0])
    prices = table(s)
    cost = [[(prices.get(i, 0) >> (20*j)) % 1048576 for j in V] for i in V]
    assert all(cost[i][j] == 0 for i in V for j in V if i >= j)
    rebate = int(re.search(r"def rebate : ℕ := (\d+)", s)[1])
    return base, list(map(integers, tickets)), cost, rebate


def layouts(base, tickets):
    seen = set()
    for i, j, k, l, w in tickets:
        assert min(i, j, k, l) >= 0 and max(i, j, k, l) < 33 and w > 0
        assert len({i, j, k, l}) == 4
        a, b, c, d = (base[t] for t in (i, j, k, l))
        assert a != b and c != d and {a, b} != {c, d}
        block = base.copy()
        block[i], block[j], block[k], block[l] = b, a, d, c
        key = frozenset(frozenset(x for x in V if block[x] == z) for z in range(12))
        assert key not in seen
        seen.add(key)
        yield block, w


def connected(L, m):
    edges = [set() for _ in range(12)]
    for x, y in enumerate(m):
        edges[L[x]].add(L[y])
    seen = {11}
    todo = [11]
    while todo:
        i = todo.pop()
        todo.extend(edges[i] - seen)
        seen.update(edges[i])
    return len(seen) == 12


def possibilities(M):
    # A common closed set cannot split any of the alternating cycles.
    # Use the side not containing the fixed root.
    both = {}
    pairs = Counter()
    for a, b in combinations(COL, 2):
        parts = []
        remaining = set(V)
        while remaining:
            u = max(remaining)
            component = {u}
            todo = [u]
            while todo:
                x = todo.pop()
                for y in (M[a][x], M[b][x]):
                    if y not in component:
                        component.add(y)
                        todo.append(y)
            if 33 not in component:
                parts.append(component)
            remaining -= component
        for z in range(1, 1 << len(parts)):
            side = frozenset().union(*(p for j, p in enumerate(parts) if z >> j & 1))
            pairs[a, b] += 1
            both.setdefault(side, set()).update([a, b])
    triple = Counter()
    for side, group in both.items():
        assert group == {c for c in COL if all(M[c][x] in side for x in side)}
        assert len(group) in (2, 3)
        if len(group) == 3:
            triple[tuple(sorted(group))] += 2
    assert len(pairs) == 350 and sum(pairs.values()) == 670
    assert len(triple) == 6 and sum(triple.values()) == 12
    return both, pairs, triple


def all_matchings(M, both):
    yield from M
    for side, group in both.items():
        for a, b in combinations(group, 2):
            for c, d in [(a, b), (b, a)]:
                yield tuple(M[c if x in side else d][x] for x in V)


def count_partitions(pairs, triples):
    # Delete the first unused colour, alone or with its companions.
    order = sorted(COL, key=lambda c: sum(c in k for k in pairs))
    choices = [[] for _ in COL]
    for group, weight in list(pairs.items()) + list(triples.items()):
        bits = sum(1 << order.index(c) for c in group)
        choices[(bits & -bits).bit_length() - 1].append((bits, weight))

    @cache
    def solve(state):
        if not state:
            return 1
        low = state & -state
        ans = solve(state ^ low)
        for bits, weight in choices[low.bit_length() - 1]:
            if state & bits == bits:
                ans += weight * solve(state ^ bits)
        return ans

    ans = solve((1 << 33) - 1)
    solve.cache_clear()
    return ans


def centre_counts(M, both, base):
    # Coefficient i counts the decompositions with i failures at the centre.
    # Pack into an integer. At 80 bits the final coefficient sum verifies
    # the calculation against the separate total.
    step = 80
    weights = Counter()
    assert all(connected(base, m) for m in M)
    for side, group in both.items():
        def miss(a, b):
            m = tuple(M[b if x in side else a][x] for x in V)
            return int(not connected(base, m))

        for a, b in combinations(sorted(group), 2):
            weights[a, b] += 1 << (step*(miss(a, b) + miss(b, a)))
        if len(group) == 3:
            a, b, c = key = tuple(sorted(group))
            for i, j in ((b, c), (c, b)):
                weights[key] += 1 << (step*(miss(a, i) + miss(i, j) + miss(j, a)))
    packed = count_partitions({k: z for k, z in weights.items() if len(k) == 2},
                              {k: z for k, z in weights.items() if len(k) == 3})
    hist = []
    while packed:
        packed, z = divmod(packed, 1 << step)
        hist.append(z)
    return hist


def sample(M, base, pool):
    side = {3, 8, 9, 15, 20, 23}
    assert all(M[i][x] in side for i in [22, 28] for x in side)
    N = M.copy()
    for a, b in [(22, 28), (28, 22)]:
        N[a] = tuple(M[b if x in side else a][x] for x in V)
    assert [i for i in COL if not connected(base, N[i])] == [28]
    assert sum(all(connected(L, m) for m in N) for L, _ in pool) == 183

    def failures(*moves):
        L = base.copy()
        for i, j in moves:
            L[i], L[j] = L[j], L[i]
        return [c for c in COL if not connected(L, N[c])]

    s, t = (4, 25), (20, 27)
    assert failures(s) == [14] and failures(t) == [1]
    assert not failures(s, t) and not failures(t, s)
    assert all(connected(pool[33][0], m) for m in N)


def main():
    assert sys.argv[1:] in ([], ["--count"])
    M = original()
    both, pairs, triples = possibilities(M)
    base, tickets, prices, rebate = read_data()
    pool = list(layouts(base, tickets))
    total = sum(w for _, w in pool)
    cap = max(w for _, w in pool)
    budget = sum(map(sum, prices)) - 33*rebate
    assert (len(pool), total, cap, budget) == (196, 1000021, 10870, 954497)
    matchings = list(all_matchings(M, both))
    assert len(matchings) == len(set(matchings)) == 1373
    for m in matchings:
        assert all(m[m[x]] == x and m[x] != x for x in V)
        charged = sum(prices[x][m[x]] for x in V)
        spoiled = sum(w for L, w in pool if not connected(L, m))
        assert spoiled + rebate <= charged
    wins = (total - budget + cap - 1) // cap
    assert wins == 5
    print(len(matchings), "matchings checked,", wins, "wins guaranteed among", len(pool))
    sample(M, base, pool)
    if sys.argv[1:]:
        count = count_partitions(pairs, triples)
        assert count == 2703841469316060875906
        print(count, "decompositions up to colour names")
        hist = centre_counts(M, both, base)
        assert count < 2**80 and sum(hist) == count
        assert sum(hist[1:]) == 635050313935772646786
        assert hist[1] == 565349258995062043850
        print("By failures at the centre", hist)


if __name__ == "__main__":
    main()
