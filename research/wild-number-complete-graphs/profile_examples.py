"""Five actual score-43 splits guaranteed to finish by the inside-edge test."""
from itertools import combinations

from profile_prices import DOUBLE, SWAP, TRIPLES, TYPES, group
from anchor import EDGES, examples, cuts


def fifth():
    """One-factorization extending a profile with seven ordinary D colours."""
    groups = ["14 56", "15 46", "24 35", "25 34", "12 36", "13 26", "23 16",
              "01 45", "04", "05", "06", "02", "03"]
    table = {tuple(map(int, e)): c for c, g in enumerate(groups, 1) for e in g.split()}
    for n in range(7, 16):
        free = [set(range(1, 16)) for _ in range(n)]
        for (i, j), c in table.items():
            free[i].remove(c)
            free[j].remove(c)
        # Colours with n-2k = 16-n unmatched old vertices must be used now.
        required = {c for c in range(1, 16) if sum(c in f for f in free) == 16-n}

        def extend(i, taken):
            if len(required-taken) > n-i:
                return False
            if i == n:
                return True
            for c in sorted(free[i]-taken, key=lambda c: (c not in required, c)):
                if extend(i+1, taken | {c}):
                    table[i, n] = c
                    return True
            return False

        assert extend(0, set())
    return [table[e] for e in EDGES]


def example(colours, root, a, b):
    # Relabel the root, a and b as 0, 123, 456 respectively.
    perm = [root, *a, *b] + sorted(set(range(16)) - {root, *a, *b})
    table = dict(zip(EDGES, colours, strict=True))
    colours = [table[tuple(sorted((perm[i], perm[j])))] for i, j in EDGES]
    rooted, ordinary = cuts(colours)
    assert 14 not in rooted and 112 not in rooted and 126 not in ordinary
    data = [[0]*5 for _ in range(15)]
    for (i, j), c in zip(EDGES, colours):
        if j < 7:
            index = (j > 3) if not i else 2+(i > 3)+(j > 3)
            data[c-1][index] += 1
    p = tuple(data.count(list(t)) for t in TYPES)
    assert sum(p) == 15
    p = min(p, tuple(p[i] for i in SWAP))
    sig = ''.join(str(p[i]) for i in DOUBLE)
    free = [t << 7 for t in TRIPLES if t << 7 not in rooted and
            not {14 | t << 7, 112 | t << 7, (511 ^ t) << 7} & ordinary]
    wins = sum((x | y | z) == 511 << 7 for x, y, z in combinations(free, 3))
    return sig, group(p), 84-len(free), wins


def examples43():
    sharp = dict(examples())["Sharp40"]
    inputs = [(0, (5, 6, 8), (11, 12, 13)), (0, (5, 7, 15), (8, 12, 14)),
              (1, (3, 5, 10), (11, 13, 14)), (2, (0, 6, 14), (1, 4, 13))]
    results = [example(sharp, *start) for start in inputs]
    results.append(example(fifth(), 0, (1, 2, 3), (4, 5, 6)))
    expected = [("21021111", 36, 47), ("21022110", 36, 48), ("11032020", 32, 62),
                ("11031021", 36, 51), ("22030010", 35, 54)]
    for (sig, key, marks, wins), exp in zip(results, expected, strict=True):
        assert (sig, marks, wins) == exp
        assert key[:4] in [(4, 1, 3, 2), (1, 2, 2, 1)]
        print(sig, key, marks, wins)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O for certificate checks.")
    examples43()
