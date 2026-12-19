"""Exact checks for the seven-slot construction. Python 3.10+, standard library."""

from itertools import combinations, permutations, product


def dot(a, b):
    return (a & b).bit_count() % 2


def geometry():
    slots = range(1, 8)
    patterns = set()
    copies = [[0] * 3 for _ in slots]
    bases = 0
    for basis in permutations(slots, 3):
        a, b, c = basis
        if a ^ b == c:
            continue
        bases += 1
        rows = [next(j for j, v in enumerate(basis) if dot(u, v)) for u in slots]
        assert [rows.count(j) for j in range(3)] == [4, 2, 1]
        for j in range(3):
            pattern = frozenset(u for u, r in zip(slots, rows) if r == j)
            patterns.add(pattern)
        for i, j in enumerate(rows):
            copies[i][j] += 1
    assert copies == [[96, 48, 24]] * 7
    assert all(len(p | q) < 7 for p in patterns for q in patterns)
    assert all(sum(dot(u, v) for v in slots) == 4 for u in slots)
    print(f"{bases} ordered bases, {len(patterns)} support patterns, "
          f"{len(patterns)**2} ordered pairs")


def local_pricing():
    # Arbitrary scores, including nonmonotone ones, on all nonempty subsets
    # of three points. Price is four, so all arithmetic stays integral.
    universe = range(8)
    subsets = [[x for x in universe if not x & s] for s in universe]
    sizes = [x.bit_count() for x in universe]
    decisions = 0
    for values in product((0, 3, 8, 13), repeat=7):
        u = (0, *values)
        net = [u[x] - 3 * sizes[x] for x in universe]
        best = [max(net[x] for x in xs) for xs in subsets]
        D = min(4 * sizes[s] + best[s] for s in universe)
        maximizers = [[x for x in xs if net[x] == best[s]]
                      for s, xs in enumerate(subsets)]
        for a in maximizers[0]:
            for b in maximizers[a]:
                for c in maximizers[a | b]:
                    assert not (a & b or a & c or b & c)
                    lhs = 4*u[a] + 2*u[b] + u[c]
                    assert lhs >= 7*D + 2*sizes[b] + 3*sizes[c]
                    decisions += 1
    print(f"{4**7} subset scores, {decisions} maximizing paths with ties")


def crossing():
    # A block may have tied optimal deletion sizes. Check the switching
    # claim for every list of three allowed sizes sets from 0 through 3.
    options = [s for r in range(1, 5) for s in combinations(range(4), r)]
    tested = 0
    for allowed in product(options, repeat=3):
        tuples = list(product(*allowed))
        for high in tuples:
            for low in tuples:
                for T in range(sum(low), sum(high)):
                    point = list(high)
                    for i, v in enumerate(low):
                        point[i] = v
                        if sum(point) <= T:
                            break
                    assert tuple(point) in tuples
                    assert T - 2 <= sum(point) <= T
                    tested += 1
    print(f"{tested} price crossings")


if __name__ == "__main__":
    geometry()
    local_pricing()
    crossing()
