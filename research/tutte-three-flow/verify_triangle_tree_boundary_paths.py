"""Check the triangle-tree boundary formula against direct ternary orientations."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product


def triangle_trees(order):
    def extend(faces, edges, colors):
        if len(colors) == order:
            yield faces, edges, colors
            return
        x = len(colors)
        for u, v in sorted(edges):
            yield from extend(faces + [(u, v, x)], edges | {(u, x), (v, x)},
                              colors + [3 - colors[u] - colors[v]])

    yield from extend([(0, 1, 2)], {(0, 1), (0, 2), (1, 2)}, [0, 1, 2])


def color_paths(faces, colors):
    paths = {}
    for color in range(3):
        adj = defaultdict(list)
        for i, face in enumerate(faces):
            owner = next(v for v in face if colors[v] == color)
            opposite = tuple(v for v in face if v != owner)
            adj[owner].append((opposite, i))
            adj[opposite].append((owner, i))
        for start in range(len(colors)):
            if colors[start] != color:
                continue
            stack = [(start, None, 0)]
            while stack:
                at, parent, mask = stack.pop()
                if isinstance(at, int) and at > start:
                    paths[start, at] = mask
                for nxt, face in adj[at]:
                    if nxt != parent:
                        stack.append((nxt, at, mask | (1 << face)))
    return paths


def predicted_missing(faces, paths, chords, order):
    used = 0
    for chord in chords:
        if chord not in paths or paths[chord] & used:
            return frozenset()
        used |= paths[chord]
    active = [f for i, f in enumerate(faces) if not used & (1 << i)]
    missed = set()
    for signs in product((-1, 1), repeat=len(active)):
        demand = [0] * order
        for face, sign in zip(active, signs):
            for v in face:
                demand[v] += sign
        missed.add(tuple(a % 3 for a in demand))
    return missed


def check_order(order):
    balanced = frozenset(b for b in product(range(3), repeat=order) if sum(b) % 3 == 0)
    all_edges = list(combinations(range(order), 2))
    zero = (0,) * order
    transitions = {}
    for edge in all_edges:
        u, v = edge
        table = {}
        for base in balanced:
            choices = []
            for sign in (-1, 1):
                updated = list(base)
                updated[u] = (updated[u] + sign) % 3
                updated[v] = (updated[v] - sign) % 3
                choices.append(tuple(updated))
            table[base] = choices
        transitions[edge] = table

    @lru_cache(maxsize=None)
    def response(edges):
        if not edges:
            return frozenset({zero})
        previous = response(edges[:-1])
        if len(previous) == len(balanced):
            return balanced
        table = transitions[edges[-1]]
        return frozenset(y for x in previous for y in table[x])

    count = 0
    for faces, tree, colors in triangle_trees(order):
        paths = color_paths(faces, colors)
        extras = [e for e in all_edges if e not in tree]
        chord_sets = [s for length in range(len(extras) + 1)
                      for s in combinations(extras, length)]
        chord_sets += [(e, e) for e in all_edges]
        chord_sets += [(e,) for e in tree]
        for chords in chord_sets:
            expected = predicted_missing(faces, paths, chords, order)
            edges = tuple(sorted([*tree, *chords]))
            assert balanced - response(edges) == expected, (faces, chords)
            count += 1
    print(f'{order} vertices: {count} triangle-tree and chord combinations verified')


if __name__ == '__main__':
    for n in range(3, 7):
        check_order(n)
