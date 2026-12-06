"""Check cap matching sections and the auxiliary-tree triangle potentials."""

from functools import lru_cache
from itertools import combinations

from verify_triangle_tree_boundary_paths import color_paths, triangle_trees


def matchings(sites):
    if not sites:
        yield ()
        return
    a, *others = sites
    for i, b in enumerate(others):
        for rest in matchings(others[:i] + others[i + 1:]):
            yield ((a, b),) + rest


def check_cap_sections(n):
    pairs = tuple(combinations(range(n), 2))

    @lru_cache(maxsize=None)
    def response(edges):
        if not edges:
            return {(0,) * n}
        a, b = edges[-1]
        choices = set()
        for old in response(edges[:-1]):
            for sign in (-1, 1):
                d = list(old)
                d[a] = (d[a] + sign) % 3
                d[b] = (d[b] - sign) % 3
                choices.add(tuple(d))
        return choices

    for mask in range(1 << len(pairs)):
        edges = tuple(e for i, e in enumerate(pairs) if mask & (1 << i))
        odd = [v for v in range(n) if sum(v in e for e in edges) % 2]
        assert any(response(m) <= response(edges) for m in matchings(odd))
    return 1 << len(pairs)


def check_potentials(n):
    checked = 0
    for faces, edges, colors in triangle_trees(n):
        sockets = [5 - sum(v in e for e in edges) for v in range(n)]
        if min(sockets) < 0:
            continue
        paths = color_paths(faces, colors)
        for target in range(len(faces)):
            phi = [0, 0, int(target == 0)]
            for i, (v, w, x) in enumerate(faces[1:], start=1):
                assert x == len(phi)
                phi.append((int(i == target) - phi[v] - phi[w]) % 3)
            assert all(sum(phi[v] for v in f) % 3 == int(i == target)
                       for i, f in enumerate(faces))
            for (a, b), path in paths.items():
                assert (phi[a] != phi[b]) == bool(path & (1 << target))
            for color in range(3):
                occupied = {phi[v] for v in range(n) if colors[v] == color}
                assert len(occupied) <= 2
                if len(occupied) == 2:
                    (third,) = set(range(3)) - occupied
                    sizes = [sum(sockets[v] for v in range(n)
                                 if (phi[v] + t * (colors[v] - color)) % 3 == third)
                             for t in range(3)]
                    assert any(count % 2 == 0 for count in sizes)
            checked += 1
    return checked


if __name__ == '__main__':
    graphs = sum(check_cap_sections(n) for n in range(2, 6))
    potentials = sum(check_potentials(n) for n in range(3, 8))
    print(f'{graphs} cap graph responses contain a full matching section')
    print(f'{potentials} triangle potentials satisfy the path and parity identities')
