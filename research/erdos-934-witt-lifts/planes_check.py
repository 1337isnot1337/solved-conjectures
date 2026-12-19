"""Small checks for the partition argument. Standard library only."""

from collections import Counter
from itertools import combinations, product


def equality_patterns(prefix, n):
    if len(prefix) == n:
        yield prefix
        return
    for label in range(max(prefix, default=-1) + 2):
        yield from equality_patterns(prefix + (label,), n)


def tie_test(n):
    # Name each part through z. A pair intersection has the name of one
    # endpoint. In any triple two equal intersections force all three equal.
    counts = Counter()
    pairs = list(combinations(range(n), 2))
    triangles = [list(combinations(t, 2)) for t in combinations(range(n), 3)]
    for names in equality_patterns((), n):
        options = [sorted({names[i], names[j]}) for i, j in pairs]
        for choice in product(*options):
            labels = dict(zip(pairs, choice))
            if all(len({labels[e] for e in t}) != 2 for t in triangles):
                counts[len(set(choice))] += 1
    return counts


def components(universe, neighbors):
    left = set(universe)
    while left:
        group = {left.pop()}
        todo = list(group)
        while todo:
            found = left.intersection(neighbors(todo.pop()))
            group.update(found)
            left.difference_update(found)
            todo.extend(found)
        yield frozenset(group)


def example(p, changed):
    # Points are (x0, x1, y0, y1). For each slope s the blocks are
    # y0 = s x0 + c, y1 = s x1 + d + u x0, with multiplicity p.
    points = set(product(range(p), repeat=4))
    colors = []
    for s in range(p):
        lines = []
        for c, d, u in product(range(p), repeat=3):
            block = frozenset((x, t, (s*x+c) % p, (s*t+d+u*x) % p)
                              for x, t in product(range(p), repeat=2))
            lines.extend([block] * p)
        colors.append(lines)
    vertical = []
    for c in range(p):
        if changed and c == 0:
            # One of the vertical components is split into smaller components.
            for d in range(p):
                block = frozenset((c, d, y, t) for y, t in product(range(p), repeat=2))
                vertical.extend([block] * (p*p))
        else:
            for d, u in product(range(p), repeat=2):
                block = frozenset((c, (d+u*y) % p, y, t)
                                  for y, t in product(range(p), repeat=2))
                vertical.extend([block] * p)
    colors.append(vertical)

    # Recover the partitions using only the blocks.
    classes, supports = [], []
    for color in colors:
        assert len(color) == len(points)
        assert all(len(block) == p*p for block in color)
        assert Counter(x for block in color for x in block) == Counter(dict.fromkeys(points, p*p))
        links = {x: set() for x in points}
        for block in set(color):
            for x in block:
                links[x].update(block)
        supports.append(links)
        partition = list(components(points, links.get))
        classes.append(partition)
        for group in partition:
            parts = list(components(group, lambda x: group - links[x]))
            assert len(parts) >= 2
            assert max(map(len, parts)) * p <= len(group)
            assert len(group) * p <= len(points)
    for i, j in combinations(range(len(colors)), 2):
        for B, D in product(set(colors[i]), set(colors[j])):
            assert len(B & D) == 1
        for B, D in product(classes[i], classes[j]):
            assert len(B & D) * len(points) == len(B) * len(D)
    missed = sum(len(points - set().union(*(links[x] for links in supports))) for x in points)
    assert (missed > 0) == changed

    # Recover the quotient from just p colors. Complete its missing lines.
    atoms = [B & D for B, D in product(classes[0], classes[1])]
    lines = []
    for partition in classes[:p]:
        for group in partition:
            line = {i for i, A in enumerate(atoms) if A <= group}
            assert len(line) == p and sum(len(atoms[i]) for i in line) == len(group)
            lines.append(line)
    joined = {i: set().union(*(line for line in lines if i in line))
              for i in range(p*p)}
    missing = {frozenset({i} | (set(joined) - joined[i])) for i in joined}
    assert len(missing) == p and all(len(line) == p for line in missing)
    lines.extend(missing)
    assert all(sum(i in L and j in L for L in lines) == 1
               for i, j in combinations(joined, 2))
    print("field", p, "vertical class sizes", dict(Counter(map(len, classes[-1]))),
          "ordered separated pairs", missed, "completed lines", len(lines))


if __name__ == "__main__":
    for m in (3, 4, 5):
        counts = tie_test(m)
        assert (len(counts) > 1) == (m == 3)
        print(m, "classes, valid patterns by distinct intersections", dict(counts))
    for changed in (False, True):
        example(5, changed)
    squares = {x*x % 7 for x in range(7)}
    assert squares & {-x % 7 for x in squares} == {0}
