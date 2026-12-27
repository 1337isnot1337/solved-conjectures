"""Small exhaustive checks of internal orientation patterns. Python 3.10+."""
from itertools import combinations, combinations_with_replacement, product


def boundaries(n, edges):
    reach = {(0,) * n}
    for u, v in edges:
        options = set()
        for b in reach:
            for sign in (-1, 1):
                c = list(b)
                c[u] = (c[u] + sign) % 3
                c[v] = (c[v] - sign) % 3
                options.add(tuple(c))
        reach = options
    return reach


def cubic():
    bipartite = list(product(range(3), range(3, 6)))
    prism = [(i, i + 3) for i in range(3)]
    prism += list(combinations(range(3), 2)) + list(combinations(range(3, 6), 2))
    required = {b for b in product(range(3), repeat=6)
                if sum(b) % 3 == 0 and sum(b[:3]) % 3}
    for name, edges in [('prism', prism), ('K3,3', bipartite)]:
        reach = boundaries(6, edges)
        assert required <= reach
        print(name, 'all', len(reach), 'required', len(required))
    # One pair at each distinguished vertex. Two pairs of links between
    # each of the two matched pairs of other vertices. Permutations act freely.
    matched = [(i, i + 3) for i in (1, 2)] * 2
    demands = boundaries(6, matched)
    assert demands <= reach
    print('paired-link requirements', len(demands))
    spine = list(product(range(3), range(3, 8))) + [(3, 4)]
    complete = boundaries(8, spine)
    assert len(complete) == 3 ** 7 and all(sum(x) % 3 == 0 for x in complete)
    print('augmented K3,5', len(complete))


def wheels():
    for n in range(3, 11):
        edges = [(i, (i+1) % n) for i in range(n)] + [(i, n) for i in range(n)]
        reach = boundaries(n+1, edges)
        assert len(reach) == 3 ** n - n % 2
        assert ((0,) * (n+1) in reach) == (n % 2 == 0)
    print('wheel rim lengths 3 through 10 passed')


def terminal_cells():
    # A hypothetical triple of deficient cuts gives at most nine edges
    # between occupied cells. There can be at most one odd cell and we
    # may choose its label to be 1 by translating by an even word.
    examined = 0
    for words in [(0, 3, 5, 6), (0, 3, 5, 6, 1)]:
        pairs = list(combinations(words, 2))
        for m in range(4, 10):
            for edges in combinations_with_replacement(pairs, m):
                if sum((a ^ b).bit_count() for a, b in edges) > 9:
                    continue
                if any(sum(w in e for e in edges) < (5 if w == 1 else 2)
                       for w in words):
                    continue
                examined += 1
                assert max(sum(bool((a ^ b) & (1 << i)) for a, b in edges)
                           for i in range(3)) >= 4
    print('low-cost terminal cell multigraphs', examined)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    cubic()
    wheels()
    terminal_cells()
