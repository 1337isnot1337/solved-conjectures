"""Check the even double torus and the Petersen rotation calculation."""

from collections import Counter, defaultdict
from itertools import product

FACES = [
    (12, 0, 4, 2, 7, 3, 5, 1, 14, 15),
    (7, 6, 1, 5, 4, 0, 8, 3),
    (6, 7, 2, 9, 11, 10, 15, 14, 17, 16),
    (6, 16, 10, 11, 13, 17, 14, 1),
    (11, 9, 8, 0, 12, 13),
    (9, 2, 4, 5, 3, 8),
    (12, 15, 10, 16, 17, 13),
]


def edges_of(walk):
    return zip(walk, walk[1:] + walk[:1])


def edge(u, v):
    return tuple(sorted((u, v)))


def graph(edges):
    nb = defaultdict(set)
    for u, v in edges:
        assert u != v
        nb[u].add(v)
        nb[v].add(u)
    return nb


def component(nb, x):
    seen = {x}
    for _ in nb:
        seen |= {y for v in seen for y in nb[v]}
    return seen


def surface():
    darts = {}
    turn = defaultdict(dict)
    for i, face in enumerate(FACES):
        assert len(face) % 2 == 0 and len(face) == len(set(face))
        for j, (u, v) in enumerate(edges_of(face)):
            assert (u, v) not in darts
            darts[u, v] = i
            turn[u][face[j - 1]] = v
    nb = graph(darts)
    assert set(nb) == set(range(18)) == component(nb, 0)
    for u, around in turn.items():
        assert len(nb[u]) == 3
        assert around.keys() == nb[u] == set(around.values())
        assert all(around[v] != v for v in nb[u])  # one 3-cycle
    for u, v in darts:
        assert darts[u, v] != darts[v, u]
    edges = {edge(*p) for p in darts}
    assert len(nb) - len(edges) + len(FACES) == -2
    # A two-edge essential cycle in the triangulation.
    assert all({darts[u, v], darts[v, u]} == {0, 1}
               for u, v in [(0, 4), (1, 5)])
    assert component(graph(edges - {(0, 4), (1, 5)}), 0) == set(nb)
    return edges


def factors(nb, remaining):
    if not remaining:
        yield set()
        return
    u = min(remaining)
    for v in nb[u] & remaining:
        for rest in factors(nb, remaining - {u, v}):
            yield rest | {edge(u, v)}


def complements(edges):
    nb = graph(edges)
    for matching in factors(nb, set(nb)):
        rem = graph(edges - matching)
        assert set(rem) == set(nb) and all(len(s) == 2 for s in rem.values())
        lengths = []
        left = set(nb)
        while left:
            cycle = component(rem, min(left))
            lengths.append(len(cycle))
            left -= cycle
        yield tuple(sorted(lengths))


def petersen(v):
    return {edge(v[i], v[(i + 1) % 5]) for i in range(5)} | {
        edge(v[i], v[i + 5]) for i in range(5)} | {
        edge(v[i + 5], v[(i + 2) % 5 + 5]) for i in range(5)}


def decomposition(edges):
    A = {0, 2, 3, 4, 5, 7, 8, 9}
    assert {e for e in edges if len(A.intersection(e)) == 1} == {
        (0, 12), (6, 7), (1, 5), (9, 11)}
    assert {e for e in edges if set(e) <= A} | {
        (0, 18), (7, 18), (5, 19), (9, 19), (18, 19)
    } == petersen([0, 4, 2, 7, 18, 8, 5, 9, 3, 19])
    assert {e for e in edges if A.isdisjoint(e)} | {
        (6, 12), (1, 11)
    } == petersen([1, 6, 16, 10, 11, 14, 12, 17, 15, 13])


def strong_rotations():
    nb = graph(petersen(range(10)))
    for signs in product((1, -1), repeat=9):
        turns = {}
        for u, sign in enumerate((1,) + signs):
            order = sorted(nb[u])[::sign]
            for x, y in edges_of(order):
                turns[x, u] = (u, y)
        lengths = []
        while turns:
            start = dart = next(iter(turns))
            walk = []
            while True:
                walk.append(dart[0])
                dart = turns.pop(dart)
                if dart == start:
                    break
            if len(set(walk)) < len(walk):
                break
            lengths.append(len(walk))
        else:
            yield tuple(sorted(lengths))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to keep assertions enabled.')
    edges = surface()
    decomposition(edges)
    counts = Counter(complements(edges))
    assert counts == {(5, 13): 12, (9, 9): 4, (5, 5, 8): 3}
    assert Counter(complements(petersen(range(10)))) == {(5, 5): 6}
    rotations = Counter(strong_rotations())
    assert rotations == {(5, 5, 5, 6, 9): 20}
    print('Orientable double torus, triangular faces:', 18)
    print('Complement lengths:', counts)
    print('Petersen rotations with facial cycles:', rotations)
