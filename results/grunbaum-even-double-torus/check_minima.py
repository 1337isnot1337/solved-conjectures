"""Classify the small cores by exact covers of their angles. Python 3.12+."""

from collections import defaultdict
from itertools import combinations

from check_even import (FACES, complements, component, edge, edges_of, graph,
                        petersen, surface)


# The other Blanusa graph, using the vertex numbers on p. 96 of Orbanic et al.
DOUBLE = {
    (1, 2), (1, 4), (1, 15), (2, 3), (2, 5), (3, 10), (3, 17), (4, 6),
    (4, 8), (5, 7), (5, 8), (6, 7), (6, 12), (7, 9), (8, 10), (9, 10),
    (9, 11), (11, 14), (11, 16), (12, 13), (12, 16), (13, 14), (13, 15),
    (14, 17), (15, 18), (16, 18), (17, 18),
}


def check_weak(edges, expected):
    nb = graph(edges)
    assert len(edges) == 27 and len(nb) == 18
    assert all(len(n) == 3 for n in nb.values())
    assert all(nb[x].isdisjoint(nb[y]) for x, y in edges)
    # All cuts of size <=3 have a singleton side. Include isolated vertices.
    for size in range(4):
        for cut in combinations(edges, size):
            g = graph(edges.difference(cut))
            for v in nb:
                g.setdefault(v, set())
            sizes = []
            todo = set(nb)
            while todo:
                block = component(g, min(todo))
                sizes.append(len(block))
                todo -= block
            assert sorted(sizes) in ([18], [1, 17])
    lengths = list(complements(edges))
    assert len(lengths) == expected and all(any(c % 2 for c in row) for row in lengths)


def cycles(nb):
    def extend(path, used):
        for v in sorted(nb[path[-1]]):
            if v < path[0]:
                continue
            if v == path[0] and len(path) > 2 and path[1] < path[-1]:
                yield tuple(path)
            if v not in used:
                yield from extend(path + [v], used | {v})
    for start in sorted(nb):
        yield from extend([start], {start})


def covers(edges, even=True):
    nb = graph(edges)
    idx = {(u, a, b): j for j, (u, a, b) in enumerate(
        (u, a, b) for u in sorted(nb) for a, b in combinations(sorted(nb[u]), 2))}
    replies = [[] for _ in range(len(idx))]
    for cycle in cycles(nb):
        if even and len(cycle) % 2:
            continue
        ids = [idx[(v, *edge(cycle[i-1], cycle[(i+1) % len(cycle)]))]
               for i, v in enumerate(cycle)]
        mask = sum(1 << j for j in ids)
        for j in ids:
            replies[j].append((mask, cycle))

    def partition(rem, chosen):
        if not rem:
            yield chosen
            return
        j = (rem & -rem).bit_length() - 1
        for mask, cycle in replies[j]:
            if mask & rem == mask:
                yield from partition(rem ^ mask, chosen + (cycle,))

    yield from partition((1 << len(idx)) - 1, ())


def orientable(faces):
    shared = {}
    adj = [[] for _ in faces]
    for i, face in enumerate(faces):
        for u, v in edges_of(face):
            key = edge(u, v)
            if key in shared:
                j, flag = shared.pop(key)
                flip = (flag == (u < v))
                adj[i].append((j, flip))
                adj[j].append((i, flip))
            else:
                shared[key] = (i, u < v)
    assert not shared
    sign = {0: False}
    todo = [0]
    while todo:
        i = todo.pop()
        for j, flip in adj[i]:
            new = sign[i] ^ flip
            if j in sign:
                if sign[j] != new:
                    return False
            else:
                sign[j] = new
                todo.append(j)
    assert len(sign) == len(faces)
    return True


def automorphisms(edges):
    nb = graph(edges)
    order = [min(nb)]
    while len(order) < len(nb):
        # Place highly constrained vertices early.
        order.append(max(set(nb) - set(order), key=lambda i: len(set(order) & nb[i])))

    def extend(partial):
        if len(partial) == len(nb):
            yield partial.copy()
            return
        v = order[len(partial)]
        options = set(nb) - set(partial.values())
        for u, image in partial.items():
            if u in nb[v]:
                options &= nb[image]
            else:
                options -= nb[image]
        for w in sorted(options):
            partial[v] = w
            yield from extend(partial)
            del partial[v]

    yield from extend({})


def encode(faces, perm):
    # The edge set of a simple cycle forgets just the start and direction.
    return tuple(sorted(tuple(sorted(edge(perm[u], perm[v]) for u, v in edges_of(face)))
                        for face in faces))


def surface_name(edges, faces):
    euler_genus = 2 + len(edges) - len(graph(edges)) - len(faces)
    if orientable(faces):
        assert euler_genus % 2 == 0
        return "S" + str(euler_genus // 2)
    return "N" + str(euler_genus)


def classify(edges, even_only, aut_count, expected):
    maps = list(automorphisms(edges))
    assert len(maps) == aut_count
    identity = {v: v for v in graph(edges)}
    labeled = defaultdict(set)
    orbits = defaultdict(set)
    for faces in covers(edges, even_only):
        name = surface_name(edges, faces)
        code = encode(faces, identity)
        assert code not in labeled[name]
        labeled[name].add(code)
        orbits[name].add(min(encode(faces, p) for p in maps))
        if not even_only:
            assert sorted(map(len, faces)) == {
                "S1": [5, 5, 5, 6, 9],
                "N1": [5, 5, 5, 5, 5, 5],
                "N2": [5, 5, 6, 6, 8],
            }[name]
    table = {s: (len(labeled[s]), len(orbits[s])) for s in sorted(labeled)}
    assert table == expected
    print(table)
    return labeled


def witness(text):
    digits = '0123456789ABCDEFGH'
    return tuple(tuple(digits.index(c) for c in block) for block in text.split())


def main():
    p = petersen(range(10))
    a = surface()
    check_weak(a, 19)
    check_weak(DOUBLE, 20)
    print("Labeled cycle systems and map classes")
    print("Petersen, all facial cycles")
    pet = classify(p, False, 120, {"N1": (2, 1), "N2": (30, 1), "S1": (20, 1)})
    print("19 perfect matchings, even facial cycles")
    first = classify(a, True, 4, {"S2": (2, 1), "S3": (16, 4), "N4": (2, 1),
                                  "N5": (42, 11), "N6": (32, 8)})
    print("20 perfect matchings, even facial cycles")
    classify(DOUBLE, True, 8, {"N5": (92, 13), "N6": (48, 6)})

    identity = {v: v for v in range(18)}
    assert encode(FACES, identity) in first["S2"]
    klein = witness("01234 01683275 049685 12796 349758")
    assert encode(klein, identity) in pet["N2"]
    assert [i for i, face in enumerate(klein) if len(face) % 2] == [0, 3]
    assert [i for i, face in enumerate(klein) if 1 in face] == [0, 1, 3]
    cases = {
        "S3": "0427351EFAGHDB98 04516GHEFC 08376GABDC 16729BAFCDHE 245389",
        "N5": "042738 04516GHEFC 089BDC 15389276GABDHE 16735429BAFE AFCDHG",
        "N6": "0427351EFAGHDB98 04516GABDC 08376GHEFC 16729BAFCDHE 245389",
    }
    for name, text in cases.items():
        assert encode(witness(text), identity) in first[name]
    print("All five displayed maps verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep assertions enabled.")
    main()
