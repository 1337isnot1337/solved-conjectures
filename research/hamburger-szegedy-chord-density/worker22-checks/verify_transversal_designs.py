from collections import defaultdict
from itertools import combinations, product


def design(q):
    def add(a, b):
        return a ^ b if q == 4 else (a + b) % q

    def twice(b):
        return ((b << 1) ^ (7 if b & 2 else 0)) if q == 4 else 2 * b % q

    return {
        (a, b): [(0, a), (1, b), (2, add(a, b)), (3, add(a, twice(b)))]
        for a, b in product(range(q), repeat=2)
    }


def spliced(q):
    seed = design(q)
    data = {(0, l): [] for l in seed}
    i = 0
    for l, ps in seed.items():
        for p in ps:
            i += 1
            for k, bs in seed.items():
                data[i, k] = [(i, b) if (k, b) != (l, p) else (0, p) for b in bs]
            data[0, l].append((i, p))
    pairset = set()
    deg = defaultdict(int)
    for ps in data.values():
        assert {v[1][0] for v in ps} == set(range(4))
        for v in ps:
            deg[v] += 1
        for a, b in combinations(sorted(ps), 2):
            assert (a, b) not in pairset
            pairset.add((a, b))
    assert set(deg.values()) == {q}
    assert i == 4 * q * q > len(seed) + 4 * q
    print(q, len(data), len(deg), i)


for q in [4, 5, 7]:
    spliced(q)
for q in (5, 7, 11, 13, 17, 19):
    seed = design(q)
    order = [
        p
        for i in range(q)
        for p in [(0, i), (1, i), (2, (2 * i + 1) % q), (3, 3 * i % q)]
    ]
    lookup = {
        frozenset(pair): lab for lab, ps in seed.items() for pair in combinations(ps, 2)
    }
    labs = [lookup[frozenset(pair)] for pair in zip(order, order[1:] + order[:1])]
    assert len(set(labs)) == len(set(order)) == 4 * q
    assert set((b - a) % q for a, b in labs) == {
        0,
        q - 1,
        q - 3,
        -3 * pow(2, -1, q) % q,
    }
print("six explicit rainbow cycles checked")
