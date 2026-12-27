"""Check the residual light cases at nine and ten points.

Run python3 -I -B check_light.py with no third-party dependencies.
The search fixes the link of one high point and enforces the host cap.
A second check constructs both middle-pair types directly.
"""

from collections import Counter
from itertools import combinations, permutations


def subsets(vertices, k):
    return [frozenset(t) for t in combinations(sorted(vertices), k)]


def shadow(edges):
    return frozenset(t for e in edges for t in subsets(e, len(e) - 1))


def links():
    """Seven triples opposite point 6 with six neighbours and eleven pairs."""
    seen = set()
    for row in combinations(subsets(range(6), 3), 7):
        triples = frozenset(row)
        # Eleven pairs on six points necessarily use all six.
        if triples in seen or len(shadow(triples)) != 11:
            continue
        for p in permutations(range(6)):
            seen.add(frozenset(frozenset(p[i] for i in t) for t in row))
        yield frozenset(t | {6} for t in row)
    assert len(seen) == 4500


def completions(root, n, target, counts):
    """Generate the remaining cliques in increasing order, pruning only
    when too few individually affordable choices remain."""
    vertices = set(range(n))
    triples = subsets(vertices, 3)
    at = [frozenset(t for t in triples if v in t) for v in range(n)]
    choices = subsets(vertices - {6}, 4)
    faces = {q: frozenset(subsets(q, 3)) for q in choices}

    def visit(family, host, suffix):
        counts[n] += 1
        k = target - len(family)
        if k == 0:
            yield family
            return
        possible = []
        for q in suffix:
            after = host | faces[q]
            if all(len(at[i] & after) <= 11 for i in q):
                possible.append(q)
        for i in range(len(possible) - k + 1):
            q = possible[i]
            yield from visit(family | {q}, host | faces[q], possible[i + 1:])

    start = shadow(root)
    assert all(len(at[i] & start) <= 11 for i in vertices)
    yield from visit(root, start, choices)


def identify(family):
    """Recover the two centres and both pair partitions, then rebuild."""
    vertices = set(range(10))
    host = shadow(family)
    assert len(host) == 36
    assert sorted(sum(v in t for t in host) for v in vertices) == [10] * 2 + [11] * 8
    assert set(family) == {q for q in subsets(vertices, 4) if shadow([q]) <= host}
    assert max(sum(t <= u for t in host) for u in subsets(vertices, 6)) <= 15
    degrees = {v: sum(v in q for q in family) for v in vertices}
    assert sorted(degrees.values()) == [6] * 6 + [7] * 4
    sides = {frozenset().union(*(q for q in family if v in q))
             for v in vertices if degrees[v] == 7}
    assert len(sides) == 2
    left, right = sides
    middle = left & right
    assert len(middle) == 4
    first, second, rebuilt = [], [], set()
    for index, side in enumerate(sides, 1):
        center = side - middle
        assert len(center) == 3
        marked = frozenset(v for v in center if degrees[v] == 7)
        assert len(marked) == 2
        rebuilt.update(center | {w} for w in middle)
        for pair in subsets(middle, 2):
            joint = {edge | pair for edge in subsets(center, 2)}
            if joint <= family:
                first.append(pair)
                rebuilt.update(joint)
            elif marked | pair in family:
                second.append(pair)
                rebuilt.add(marked | pair)
        assert len(first) == len(second) == index
        assert len(rebuilt) == 8 * index
    assert len(first) == len(second) == 2 and rebuilt == family
    assert first[0] | first[1] == second[0] | second[1] == middle
    assert first[0] != second[0]
    kind = 'swapped' if first[0].isdisjoint(second[0]) else 'mixed'
    moment = sum(len(f & g) ** 2 for f in family for g in family)
    assert moment == {'swapped': 1108, 'mixed': 1116}[kind]
    return kind


def realizations():
    """Fix centres and marked pairs, then vary the two middle partitions."""
    left = frozenset(range(3))
    right = frozenset(range(3, 6))
    middle = frozenset(range(6, 10))
    types = {}

    def side(c, p, q):
        marked = frozenset(sorted(c)[:2])
        return ({c | {w} for w in middle}
                | {e | p for e in subsets(c, 2)}
                | {marked | q})

    for p in subsets(middle, 2):
        for q in subsets(middle, 2):
            if p == q:
                continue
            family = side(left, p, q) | side(right, middle - p, middle - q)
            kind = identify(family)
            assert kind == ('swapped' if p.isdisjoint(q) else 'mixed')
            types.setdefault(kind, set()).add((p, q))
    assert {k: len(v) for k, v in types.items()} == {'swapped': 6, 'mixed': 24}
    for kind, data in sorted(types.items()):
        p, q = next(iter(data))
        images = set()
        for order in permutations(sorted(middle)):
            labels = dict(zip(sorted(middle), order))
            images.add((frozenset(labels[i] for i in p), frozenset(labels[i] for i in q)))
        assert images == data
        print('Fixed centres and marks, type and orbit size', kind, len(data))


def main():
    realizations()
    roots = list(links())
    counts = Counter()
    found = Counter()
    for root in roots:
        for n, target in ((9, 15), (10, 16)):
            for family in completions(root, n, target, counts):
                assert n == 10
                found[identify(family)] += 1
    assert len(roots) == 11
    assert found == {'swapped': 3, 'mixed': 3}
    print(f'{len(roots)} link representatives')
    print(f'9 vertices: {counts[9]} calls, no completion')
    print(f'10 vertices: {counts[10]} calls, completions {dict(sorted(found.items()))}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    main()
