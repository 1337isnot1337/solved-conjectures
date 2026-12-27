"""Finite controls for AFFINE-MATES.md, using only the Python standard library."""

from collections import Counter, defaultdict
from itertools import product
from random import Random


def matching(edges):
    """A perfect matching by successive augmentations."""
    owner = {}

    def assign(left, seen):
        for right in edges[left]:
            if right in seen:
                continue
            seen.add(right)
            if right not in owner or assign(owner[right], seen):
                owner[right] = left
                return True
        return False

    for v in edges:
        assert assign(v, set())
    return owner


def square(n):
    return [(i, j, (i+j) % n) for i in range(n) for j in range(n)]


def weights(n, k):
    t = next(t for t in range(n) if (k + 2*t) % n == 0)
    b = (k + 2*t) // n
    cells = square(n)
    groups = [[] for _ in range(n)]
    counts = [Counter() for _ in groups]
    for i in range(t):
        options = {v: [j for j, c in enumerate(counts)
                       if all(c[a, v[a]] < 4 for a in (1, 2))]
                   for v in cells if v[0] == i}
        for j, v in matching(options).items():
            groups[j].append(v)
            counts[j].update(enumerate(v))
    arrays = []
    for group, c in zip(groups, counts):
        mult = {v: b + n*(v in group) - sum(c[x] for x in enumerate(v))
                for v in cells}
        assert min(mult.values()) >= 0
        for a in range(3):
            sums = Counter()
            for v, size in mult.items():
                sums[v[a]] += size
            assert sums == {i: k for i in range(n)}
        arrays.append(mult)
    assert all(sum(m[v] for m in arrays) == k for v in cells)
    return arrays


def detach(n, k, arrays):
    """Assign labels via edge colorings of the color-packet graphs."""
    data = []
    for j, mult in enumerate(arrays):
        for rep in range(k*k):
            for v, size in mult.items():
                data.extend((j*k*k+rep, v, []) for _ in range(size))
    for a in range(3):
        groups = defaultdict(list)
        for color, v, labels in data:
            groups[v, tuple(labels)].append((color, labels))
        for i in range(n):
            edges = defaultdict(lambda: defaultdict(list))
            packet = 0
            for (v, old), group in groups.items():
                if v[a] != i:
                    continue
                assert len(old) == a and len(group) == k**(3-a)
                for start in range(0, len(group), k):
                    for color, labels in group[start:start+k]:
                        edges[color][packet].append(labels)
                    packet += 1
            assert packet == len(edges) == len(arrays)*k*k
            for label in range(k):
                for pkt, color in matching(edges).items():
                    edges[color][pkt].pop().append(label)
                    if not edges[color][pkt]:
                        del edges[color][pkt]
            assert all(not row for row in edges.values())
    classes = defaultdict(list)
    for color, v, labels in data:
        classes[color].append((v, tuple(labels)))
    assert len({(v, tuple(labels)) for _, v, labels in data}) == len(data)
    for triples in classes.values():
        for a in range(3):
            assert len(triples) == n*k
            assert len({(v[a], u[a]) for v, u in triples}) == n*k
    return classes


def add(x, y, p):
    return tuple((a+b) % p for a, b in zip(x, y))


def dot(x, y, p):
    return sum(a*b for a, b in zip(x, y)) % p


def lift(n, p, rng):
    # The p cyclic diagonals give a p-plex for p=2 or for odd n >= p.
    cells = [v for v in square(n) if (v[1]-v[0]) % n < p]
    assert all(Counter(v[i] for v in cells) == {j: p for j in range(n)}
               for i in range(3))
    classes = detach(n, p, [dict.fromkeys(cells, 1)]*p)
    space = list(product(range(p), repeat=3))
    q = len(space)

    def random_map():
        while True:
            rows = [rng.choice(space) for _ in range(3)]
            f = {x: tuple(dot(row, x, p) for row in rows) for x in space}
            if len(set(f.values())) == q:
                return f

    identity = {x: x for x in space}
    changes = {v: (random_map(), random_map(), identity) for v in cells}
    # Choose independent covectors in each normalized block. The p=2 case
    # realizes the exceptional dimension-three condition in the proof.
    coords = {v: {x: () for x in space} for v in cells}
    labels = {}
    for a, i in product(range(3), range(n)):
        incident = [v for v in cells if v[a] == i]
        for w in space[1:]:
            extended = {}
            for v in incident:
                extended[v] = {z: coords[v][z]+(dot(w, x, p),)
                               for x, z in changes[v][a].items()}
            if all(len(set(f.values())) == p**(a+1) for f in extended.values()):
                coords.update(extended)
                labels[a, i] = w
                break
        else:
            raise AssertionError("covector choice failed")

    pieces = defaultdict(list)
    for v in cells:
        A, B, _ = changes[v]
        offset = rng.choice(space)
        for x, y in product(space, repeat=2):
            z = add(add(A[x], B[y], p), offset, p)
            u = tuple(dot(labels[a, v[a]], t, p) for a, t in enumerate((x, y, z)))
            X, Y = coords[v][A[x]], coords[v][B[y]]
            # In the independent dual coordinates one may use
            # P(X)=(X1+X2, X0, X0-X2). The first offset indexes the local pieces.
            j = (Y[0]-X[1]-X[2]) % p
            pieces[v, u, j].append(tuple(zip(v, (x, y, z))))

    used = set()
    for triples in classes.values():
        for j in range(p):
            trans = [cell for v, u in triples for cell in pieces[v, u, j]]
            assert len(trans) == n*q
            assert all(len({cell[a] for cell in trans}) == n*q for a in range(3))
            assert used.isdisjoint(trans)
            used.update(trans)
    assert len(used) == len(cells)*q*q


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for these checks.")
    for n in range(2, 28):
        for k in range(8*n, 10*n):
            if n % 2 or k % 2 == 0:
                weights(n, k)
    # This smaller nonuniform profile also passes the nonnegativity test.
    detach(3, 8, weights(3, 8))
    print("Cyclic multiplicities through order 27 and nonuniform detachment passed")
    rng = Random(2443)
    for p, n in ((2, 2), (2, 3), (2, 6), (3, 3), (3, 5)):
        for _ in range(6):
            lift(n, p, rng)
        print("Verified six partitions for p =", p, "and base order", n)
