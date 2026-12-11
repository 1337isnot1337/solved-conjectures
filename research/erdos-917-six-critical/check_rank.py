"""Exhaust the counting lemma for 3 by 3 bipartite graphs."""

from itertools import product


def spaces():
    # Closing either family under symmetric difference can only certify
    # additional edges, and preserves the rank on the right-hand side.
    vectors = range(8)
    for mask in range(1, 256, 2):
        members = [x for x in vectors if mask >> x & 1]
        if all(x ^ y in members for x, y in product(members, repeat=2)):
            yield members, len(members).bit_length() - 1


def bridges(edges):
    """9-bit mask of edges disconnecting their ends when removed."""
    answer = 0
    for a, b in edges:
        reached = {a}
        for _ in range(5):
            for x, y in edges - {(a, b)}:
                if x in reached or y in reached:
                    reached.update((x, y))
        if b not in reached:
            answer |= 1 << (3*a + b - 3)
    return answer


def check():
    subs = list(spaces())
    assert len(subs) == 16
    trials = 0
    for graph in range(512):
        edges = {(i, j+3) for i, j in product(range(3), repeat=2)
                 if graph >> (3*i+j) & 1}
        rect = {}
        for x, y in product(range(8), repeat=2):
            rect[x, y] = bridges({(a, b) for a, b in edges
                                  if x >> a & 1 and y >> (b-3) & 1})
        for (left, r), (right, s) in product(subs, repeat=2):
            certified = 0
            for x in left:
                for j in range(3):
                    single = rect[x, 1 << j]
                    if single.bit_count() == 1:
                        certified |= single
            for y in right:
                for i in range(3):
                    single = rect[1 << i, y]
                    if single.bit_count() == 1:
                        certified |= single
            for x, y in product(left, right):
                certified |= rect[x, y]
            assert certified.bit_count() <= 3*r+3*s-r*s, (graph, left, right)
            trials += 1
    print(f'{trials} graph and subspace pairs checked')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
