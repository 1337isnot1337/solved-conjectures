"""Compare the stride-three cutoff with literal windows. Standard library only."""

from functools import lru_cache
from itertools import combinations
from math import ceil, comb


def patterns(k, d):
    # A diagram is a matching between sorted prefix and suffix ranks.
    # Its paths have to be the d physical tracks, in some order.
    ranks = list(range(k))
    lengths = [len(range(i, k, d)) for i in range(d)]
    for p in combinations(ranks, k-d):
        for s in combinations(ranks, k-d):
            links = dict(zip(p, s))
            paths = []
            for start in sorted(set(ranks)-set(s)):
                row = [start]
                while row[-1] in links:
                    row.append(links[row[-1]])
                paths.append(row)
            if sorted(map(len, paths)) != sorted(lengths):
                continue
            paths.sort(key=len, reverse=True)
            pattern = [0]*k
            for i, row in enumerate(paths):
                pattern[i::d] = row
            yield pattern


def count(pattern, d, j):
    k = len(pattern)
    n = k+d*(j-1)
    pred = [0]*n
    order = sorted(range(k), key=pattern.__getitem__)
    for start in range(0, j*d, d):
        for a, b in zip(order, order[1:]):
            pred[b+start] |= 1 << (a+start)

    @lru_cache(None)
    def ways(left):
        if not left:
            return 1
        total = 0
        bits = left
        while bits:
            bit = bits & -bits
            if not pred[bit.bit_length()-1] & left:
                total += ways(left ^ bit)
            bits -= bit
        return total

    answer = ways((1 << n)-1)
    ways.cache_clear()
    return answer


def short_cases():
    rows = {
        (1, 1): "P.S P..S PPS.S PP.SS PSS.P",
        (3, 12): "PSP.S",
        (3, 15): "PS. PSSP.",
        (4, 28): "P.S. PPSS. PS.SP",
        (6, 71): "PS.PS",
        (6, 81): "PSPS.",
        (9, 234): ".PS.",
        (10, 280): "PS..",
    }

    def canonical(code):
        swap = code.translate(str.maketrans("PS", "SP"))
        return min(code, swap, code[::-1], swap[::-1])

    table = {canonical(c): v for v, row in rows.items() for c in row.split()}
    assert len(table) == 15
    seen = set()
    for d in (2, 3):
        for k in range(d+1, 2*d):
            for p in patterns(k, d):
                code = canonical("".join("P" if i in p[:k-d] else
                                         "S" if i in p[d:] else "."
                                         for i in range(k)))
                assert tuple(count(p, d, j) for j in (2, 3)) == table[code]
                seen.add(code)
    assert seen == set(table)
    print(len(seen), "short codes modulo both symmetries")


def cutoff(k):
    return 1 if k == 2 else 2 if k < 5 else max(3, ceil(k/3))


def compare(limit=10, terms=7):
    observations = set()
    diagrams = 0
    for k in range(2, limit+1):
        for d in range(1, min(4, k)):
            for p in patterns(k, d):
                seq = tuple(count(p, d, j) for j in range(1, terms+1))
                assert all(seq)
                observations.add(seq)
                diagrams += 1
        first = next(i for i in range(1, terms+1)
                     if len({s[:i] for s in observations}) == len(observations))
        assert first == cutoff(k), (k, first)
    print(diagrams, "diagrams through length", limit, "tested through", terms,
          "windows,", len(observations), "distinct prefixes")


def sharpness():
    for k in range(7, 31):
        b, a = len(range(0, k, 3)), len(range(1, k, 3))
        p = [0]*k
        p[0::3] = [2*(i+a-2)+1 for i in range(1, b+1)]
        p[1::3] = [2*i for i in range(1, a+1)]
        p[2::3] = [2*(i+a+b) for i in range(1, k//3+1)]
        assert len(set(p)) == k
        assert all(y-x == 2 for x, y in zip(p, p[3:]))
        q = [0]*k
        q[1::3] = list(range(a))
        q[0::3] = list(range(a, a+b))
        q[2::3] = list(range(k-1, a+b-1, -1))
        for j in range(1, b+1):
            baseline = count(q, 3, j)
            assert baseline == comb(2*j, j)//(j+1)
            current = count(p, 3, j)
            assert current == baseline if j < b else current > baseline
    print("equal-length sharpness examples for lengths 7 through 30")


if __name__ == "__main__":
    short_cases()
    compare()
    sharpness()
