"""Small exact checks for the multiple-input Ulam arguments (standard library)."""

from collections import Counter
from itertools import combinations, product
from random import Random


def test_intervals():
    # Normalise z=1+u/v. Scale the ordering weights by v-u.
    rng = Random(1721)
    cases = Counter()
    for r in range(5, 11):
        R = r - 1
        for _ in range(120):
            F = [0] * (1 << r)
            for _ in range(rng.randrange(1, 2*r)):
                mask = rng.randrange(1, 1 << r)
                j = rng.randrange(mask.bit_count())
                q = rng.randrange(1, 10)
                for s in range(len(F)):
                    F[s] += q * max(0, (s & mask).bit_count() - j)
            for u, v in [(0, 1), (1, r), (1, 2*r), (2, 3*r)]:
                unit = F[-1] * (v-u)
                C = F[-1] * (v-u + R*u)
                W = [x * R * (v+u) for x in F]
                left = [1 << i for i in range(r)]
                order, prefixes = [], [0]

                def take(x):
                    order.append(x)
                    prefixes.append(prefixes[-1] | x)
                    left.remove(x)

                def inc(x, s):
                    return W[x | s] - W[s]

                end = [x for x in left if W[len(W)-1-x] < C]
                if max(W[x] for x in left) >= C:
                    cases["greedy"] += 1
                    while left:
                        take(max(left, key=lambda x: inc(x, prefixes[-1])))
                elif len(end) >= 2:
                    cases["terminal"] += 1
                    for x in [x for x in left if x not in end] + end:
                        take(x)
                else:
                    cases["one" if end else "none"] += 1
                    if end:
                        x, = end
                        take(min((y for y in left if y != x), key=lambda y: inc(y, x)))
                        take(x)
                    else:
                        take(next(x for x in left
                                  if sum(inc(y, x) <= C for y in left if y != x) >= 2))
                    while left:
                        def score(x):
                            return max(inc(x, s) - j * unit
                                       for j, s in enumerate(prefixes[1:]))

                        take(max(left, key=score))

                assert sorted(order) == [1 << i for i in range(r)]
                for i in range(r):
                    for j in range(i, r):
                        m = sum(1 <= p < R for p in range(i, j+1))
                        if m:
                            assert inc(order[j], prefixes[i]) + m*unit <= (R-1)*unit+C
    assert len(cases) == 4
    print("Ordering in the sparse strip", dict(cases))


def test_equality(r):
    # In units of delta, A has all loss at one point. Some other systems
    # have tight disjoint pairs, and when r=6 one has tight triples too.
    pair = [set(range(i, i+2)) for i in range(0, r, 2)]
    triple = [set(range(i, i+3)) for i in range(0, r, 3)]
    systems = [[({1}, r)]] + [[(s, 2) for s in pair]] * (r//2)
    if r == 6:
        systems.append([(s, 3) for s in triple])
    systems.append([(set(range(r)), r)])
    assert len(systems) == r

    def weight(i, S):
        return sum(x for T, x in systems[i] if T <= S)

    # Position 0 is the row, 1 is A's heavy point, and 2,3 are safe columns.
    orders = [list(range(r)) for _ in systems]
    for i in range(1, len(systems)-1):
        orders[i][1], orders[i][-1] = orders[i][-1], orders[i][1]
    if r == 6:
        orders[-2] = [0, 3, 1, 2, 4, 5]

    def margin(assignments):
        scores = []
        for b in range(1, r):
            for S in combinations(range(1, r), b):
                sets = [{o[j] for j in S} for o in assignments]
                for i in range(r):
                    loss = sum(weight(j, T | ({0} if i == j else set()))
                               for j, T in enumerate(sets))
                    scores.append((r+1)*(b+1)-loss-r)
        return min(scores)

    assert margin([list(range(r))] * r) == 0
    assert margin(orders) > 0
    print("Strict collision margin after permuting columns, k=r =", r)


def test_switches():
    # A hit mask for each target is the inverse image of its link.
    # Intersect independent masks by exact convolution.
    rng = Random(1723)
    cube = list(product(range(2), repeat=3))
    images = [[tuple(f[2*j+x] for j, x in enumerate(e)) for e in cube]
              for f in product(range(2), repeat=6)]
    masks = [set(i for i in range(8) if m >> i & 1) for m in range(256)]
    for trial in range(240):
        K = 3 + trial % 4
        source = rng.randrange(1, 256)
        hits = Counter({source: 1})
        volume = 1
        for _ in range(K):
            target = {e for e in cube if rng.randrange(2)} or {cube[0]}
            volume *= len(target)
            inverse = Counter(sum(1 << i for i, e in enumerate(g) if e in target)
                              for g in images)
            new = Counter()
            for h, x in hits.items():
                for p, y in inverse.items():
                    new[h & p] += x*y
            hits = new
        assert sum(hits.values()) == 64**K
        assert sum(h.bit_count()*x for h, x in hits.items()) * 8**K == (
            len(masks[source]) * volume * 64**K)
        # Only the bitwise complement can be fresh after a single hit.
        fresh = sum(x for h, x in hits.items()
                    if h.bit_count() == 1 and 7-next(iter(masks[h])) in masks[source])
        tail = sum(h.bit_count()*x for h, x in hits.items() if h.bit_count() >= 2)
        assert fresh * volume <= tail * 8**K
    print("Exact multi-target switch counts for 240 binary-cube examples")


if __name__ == "__main__":
    test_intervals()
    test_equality(4)
    test_equality(6)
    test_switches()
