"""Exact overlap matrices, terminal quartets and common five-flow words."""
from functools import lru_cache
from itertools import combinations, permutations, product


def rank(rows):
    pivots = {}
    for word in rows:
        while word:
            i = word.bit_length() - 1
            if i not in pivots:
                pivots[i] = word
                break
            word ^= pivots[i]
    return len(pivots)


@lru_cache(None)
def inversions(order):
    rows = [0] * len(order)
    for j, v in enumerate(order):
        for u in order[:j]:
            if u > v:
                rows[u] |= 1 << v
                rows[v] |= 1 << u
    return tuple(rows)


def completed(rows, twist):
    return [v ^ (((twist >> i) & 1) << i) for i, v in enumerate(rows)]


@lru_cache(None)
def minimum(rows):
    return min(rank(completed(rows, bits)) for bits in range(1 << len(rows)))


def band_genus(order, twist):
    # Trace boundary components on the gaps of the spanning-tree disk.
    n = len(order)
    circle = tuple(range(n)) + order[::-1]
    parts = list(range(2 * n))

    def find(x):
        while x != parts[x]:
            x = parts[x]
        return x

    for i in range(n):
        j = circle.index(i, n)
        left = ((i - 1) % (2 * n), i)
        right = (j - 1, j) if twist >> i & 1 else (j, j - 1)
        for x, y in zip(left, right):
            parts[find(x)] = find(y)
    return n + 1 - len({find(x) for x in parts})


@lru_cache(None)
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    out = []
    for size in range(len(labels) - 1):
        for chosen in combinations(labels[1:], size):
            left = (labels[0],) + chosen
            right = tuple(i for i in labels if i not in left)
            out.extend((a, b) for a in trees(left) for b in trees(right))
    return tuple(out)


@lru_cache(None)
def orders(tree):
    if isinstance(tree, int):
        return ((tree,),)
    return tuple(p for a in orders(tree[0]) for b in orders(tree[1]) for p in (a + b, b + a))


def shape(tree):
    if isinstance(tree, int):
        return "x"
    return "(" + "".join(sorted(map(shape, tree))) + ")"


def supported(tree, word):
    if isinstance(tree, int):
        return word[tree]
    a, b = (supported(t, word) for t in tree)
    return (a + b) % 5 if a and b else 0


@lru_cache(None)
def words(tree, n):
    return {w for w in product(range(1, 5), repeat=n) if supported(tree, w)}


def genus(a, b):
    return min(minimum(inversions(tuple(p.index(v) for v in q))) for p in orders(a) for q in orders(b))


def check_pairs(n):
    labels = tuple(range(n))
    all_trees = trees(labels)
    shapes = {shape(t): t for t in all_trees}
    total, nonplanar = 0, 0
    for a in shapes.values():
        for b in all_trees:
            g = genus(a, b)
            bad = []
            for q in combinations(labels, 4):
                pq = {tuple(v for v in x if v in q) for x in orders(a)}
                rq = {tuple(v for v in x if v in q) for x in orders(b)}
                if pq.isdisjoint(rq):
                    bad.append(set(q))
            assert bool(g) == bool(bad)
            tau = min(k for k in range(n + 1) for hit in combinations(labels, k)
                      if all(edge.intersection(hit) for edge in bad))
            assert g <= 2 * tau
            assert not words(a, n).isdisjoint(words(b, n))
            total += 1
            nonplanar += bool(g)
    return total, nonplanar


def check_kernel(rows, r):
    def twins(i, j, vertices):
        return all(((rows[i] ^ rows[j]) >> k) & 1 == 0 for k in vertices if k != i and k != j)

    sites = range(len(rows))
    classes = []
    for v in sites:
        for group in classes:
            if twins(v, group[0], sites):
                group.append(v)
                break
        else:
            classes.append([v])
    if len(classes) <= 2 ** r:
        keep = [v for group in classes for v in group[:r + 2]]
    else:
        reps = [group[0] for group in classes[:2**r + 1]]
        keep = list(reps)
        for i, j in combinations(reps, 2):
            if twins(i, j, keep):
                keep.append(next(v for v in sites if v not in keep and (rows[i] ^ rows[j]) >> v & 1))
        assert len(keep) <= 2 * len(reps) - 1
    assert len(keep) <= (r + 2) * 2**r
    sub = tuple(sum(((rows[i] >> j) & 1) << k for k, j in enumerate(keep)) for i in keep)
    assert (minimum(sub) <= r) == (minimum(rows) <= r)


def rooted_tree(edges, owners, root):
    def descend(site, parent):
        children = [i for i, v in enumerate(owners) if v == site and i != root]
        for x, y in edges:
            if x == site and y != parent:
                children.append(descend(y, x))
            if y == site and x != parent:
                children.append(descend(x, y))
        assert len(children) == 2
        return tuple(children)
    return descend(owners[root], None)


def petersen():
    # Open the last of the seven socket wires between the two induced trees.
    a = rooted_tree([(0, 1), (1, 2), (2, 3), (0, 5)], [3, 0, 5, 5, 1, 2, 3], 6)
    b = rooted_tree([(6, 8), (7, 9), (9, 6), (4, 9)], [4, 4, 7, 8, 6, 7, 8], 6)
    assert genus(a, b) == 1 and not words(a, 6).isdisjoint(words(b, 6))


def heawood():
    # Nine possible root wires in a physical Fano-plane incidence graph.
    edges = [((j + k) % 7, 7 + j) for j in range(7) for k in (0, 1, 3)]
    left = {0, 1, 2, 3, 4, 7, 8}
    a_edges, b_edges, sockets = [], [], []
    for x, y in edges:
        if x in left and y in left:
            a_edges.append((x, y))
        elif x not in left and y not in left:
            b_edges.append((x, y))
        else:
            sockets.append((x, y) if x in left else (y, x))
    assert len(a_edges) == len(b_edges) == 6 and len(sockets) == 9
    assert all(sum((x, j) in edges and (y, j) in edges for j in range(7, 14)) == 1
               for x, y in combinations(range(7), 2))
    assert all(e in edges for e in [(0, 7), (1, 7), (1, 8), (2, 8), (2, 13), (0, 13)])
    maxima = []
    for root in range(9):
        a = rooted_tree(a_edges, [x for x, _ in sockets], root)
        b = rooted_tree(b_edges, [y for _, y in sockets], root)
        labels = set(range(9)) - {root}
        bad, maximum = [], 0
        for size in range(9):
            for subset in combinations(labels, size):
                s = set(subset)
                qa = {tuple(v for v in p if v in s) for p in orders(a)}
                qb = {tuple(v for v in p if v in s) for p in orders(b)}
                possible = not qa.isdisjoint(qb)
                if size == 4 and not possible:
                    bad.append(s)
                assert possible == (not any(q <= s for q in bad))
                if possible:
                    maximum = max(maximum, 1 + size)
        assert maximum <= 6  # 4(d-3)/(g-2), counting the root
        maxima.append(maximum)
    return maxima


if __name__ == "__main__":
    states = 0
    for n in range(1, 7):
        for order in permutations(range(n)):
            rows = inversions(order)
            for twist in range(1 << n):
                assert rank(completed(rows, twist)) == band_genus(order, twist)
                states += 1
            for r in (1, 2):
                check_kernel(rows, r)
    print("Rotation and twist choices checked by tracing boundary curves:", states)
    print("Native tree pairs, with nonplanar subtotals:", [check_pairs(n) for n in (4, 5)])
    petersen()
    print("Petersen has minimum rank one and a common nonzero five-flow word.")
    print("Largest planar Heawood subset including each root:", heawood())
