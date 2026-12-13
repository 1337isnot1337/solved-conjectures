"""Finite checks for TREE-RETURNS.md. Run with Python 3, assertions enabled."""

from collections import Counter
from itertools import combinations, pairwise, permutations, product


# An asymmetric tree. Include stops as well as reversals in the walks.
ADJ = ((1,), (0, 2, 3), (1,), (1, 4, 5), (3,), (3, 6), (5,))


def distance(v, w, prev=None):
    if v == w:
        return 0
    return 1 + min((distance(u, w, v) for u in ADJ[v] if u != prev), default=100)


DIST = [[distance(v, w) for w in range(len(ADJ))] for v in range(len(ADJ))]


def walks(p):
    if len(p) == 9:
        yield p
    else:
        for v in (*ADJ[p[-1]], p[-1]):
            yield from walks(p + [v])


def check_walks():
    count = tests = 0
    for root in range(len(ADJ)):
        for p in walks([root]):
            count += 1
            edges = [tuple(sorted(e)) for e in pairwise(p)]
            mult = Counter(edges)
            repeat = [0]
            for e in edges:
                repeat.append(repeat[-1] + (e[0] != e[1] and mult[e] > 1))
            length = sum(i != j for i, j in edges)
            assert 2 * repeat[-1] <= 3 * (length - DIST[root][p[-1]])
            for target in (3, 4):
                # Integer first crossings overshoot by at most one.
                ends = [next(t for t in range(s, 9)
                             if t - s + DIST[p[s]][p[t]] >= target)
                        for s in range(5)]
                assert ends == sorted(ends)
                for cell in set(t // 2 for t in ends):
                    starts = [s for s, t in enumerate(ends) if t // 2 == cell]
                    a, b = min(starts), max(starts)
                    assert b < ends[a]
                    # Width one between integer sites in a two-site cell.
                    assert b - a <= 2 + 1 + repeat[b] - repeat[a]
                    tests += 1
    print("tree walks, endpoint preimages", count, tests)


def path(v, w):
    """Leaf path in the binary heap on vertices 1 to 15."""
    left, right = [], []
    while v != w:
        left.append(v)
        right.append(w)
        v //= 2
        w //= 2
    return left + [v] + right[::-1]


def check_cycles():
    orders = cycles = dyadic = 0
    for order in permutations(range(8, 16)):
        # Quotient by swapping the two branches at each internal vertex.
        pos = {v: i for i, v in enumerate(order)}
        if any(min(pos[v] for v in range(i, i + a)) >
               min(pos[v] for v in range(i + a, i + 2 * a))
               for a in (1, 2, 4) for i in range(8, 16, 2 * a)):
            continue
        orders += 1
        gaps = [6 + j % 3 for j in range(7)]
        for i, j in combinations(range(8), 2):
            tree = path(order[j], order[i])
            baseline = len(tree) - 1 + sum(gaps[i:j])
            if baseline % 2:
                continue
            for choices in product((0, 2), repeat=j - i):
                route = [order[i]]
                for k, loss in enumerate(choices, i):
                    route.extend((k, loss, s) for s in range(gaps[k] - loss - 1))
                    route.append(order[k + 1])
                route.extend(tree[1:-1])
                assert len(set(route)) == len(route) == baseline - sum(choices)
                cycles += 1
                dyadic += len(route) & (len(route) - 1) == 0
    print("binary orders, simple cycles, dyadic cases", orders, cycles, dyadic)


def check_variation():
    pairs = 0
    for s in range(1, 10):
        m = 2**s
        total = 0
        for i, j in combinations(range(m), 2):
            r = 1 << (i ^ j).bit_length()
            x = 6 * r + j - i
            power = 1 << (x.bit_length() - 1)
            assert 2 * power < 2 * x - (j - i) <= 2 * x + (j - i) < 4 * power
            if j == i + 1:
                total += x
            pairs += 1
        assert total == m - 1 + 6 * m * s
    print("weighted binary pairs", pairs)


if __name__ == "__main__":
    check_walks()
    check_cycles()
    check_variation()
