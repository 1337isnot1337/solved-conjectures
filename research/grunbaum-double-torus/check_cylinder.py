"""Check a triangulated cylinder and the six-word obstruction, using Python 3."""

from itertools import product

from check_patch import edge, signatures, surface


CYLINDER = [
    (0, 1, 2), (3, 4, 5), (0, 2, 3), (0, 5, 6), (0, 3, 5),
    (3, 8, 4), (2, 8, 3), (4, 8, 9), (4, 7, 5), (6, 7, 10),
    (4, 9, 7), (0, 10, 1), (0, 6, 10), (1, 9, 8), (7, 9, 10),
    (1, 10, 9),
]
LEFT = [(7, 5), (6, 7), (5, 6)]
RIGHT = [(8, 1), (2, 8), (1, 2)]


def rename(word):
    order = {}
    return ''.join(str(order.setdefault(x, len(order) + 1)) for x in word)


def mixed(word):
    return len(set(word[::2])) == len(set(word[1::2])) == 3


def switches(word, other):
    """The path from position zero in colors 1 and other has one further end."""
    for j in range(1, 6):
        if word[j] in ('1', other):
            swap = {'1': other, other: '1'}
            yield rename(swap[c] if i in (0, j) else c
                         for i, c in enumerate(word))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to keep assertions enabled.')
    rim = LEFT + RIGHT
    edges = surface(CYLINDER, rim, 0)
    for circle in (LEFT, RIGHT):
        assert len({x for x, _ in circle}) == 3
        assert all(circle[i][0] == circle[(i + 1) % 3][1] for i in range(3))
    for x, _ in LEFT:
        for y, _ in RIGHT:
            assert x != y and edge(x, y) not in edges
    counts = signatures(CYLINDER, rim)
    words = {rename(w) for w in product('123', repeat=6)
             if all(w.count(c) % 2 == 0 for c in '123')}
    assert len(words) == 31 and set(counts) <= words
    assert len(counts) == 21 and sum(counts.values()) == 38
    missing = words - set(counts)
    outside = {w for w in words if mixed(w)}
    assert len(outside) == 6 and outside <= missing
    choices = {'111221': '2', '112222': '2', '112323': '2', '121332': '3'}
    assert set(choices) == missing - outside
    print('Cylinder vertices, edges, triangles:', 11, len(edges), len(CYLINDER))
    print('Colorings modulo permutation:', counts)
    for w, y in choices.items():
        targets = list(switches(w, y))
        assert targets and set(targets) <= set(counts)
        print(w, '->', *targets)
    print('Unresolved words:', *sorted(outside))
