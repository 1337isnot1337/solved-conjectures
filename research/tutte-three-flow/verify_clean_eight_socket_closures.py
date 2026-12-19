"""Compare the cut rule for eight sockets with all 105 physical closures."""

from itertools import combinations
from verify_euler_word_matching_parity import perfect_matchings


def cut_rows(n, edges):
    # Omit the vertex n-1 so complementary shores appear only once.
    incidence = [0] * n
    for i, (u, v) in enumerate(edges):
        incidence[u] ^= 1 << i
        incidence[v] ^= 1 << i
    cuts = [0]
    for subset in range(1, 1 << (n - 1)):
        bit = subset & -subset
        cut = cuts[subset ^ bit] ^ incidence[bit.bit_length() - 1]
        cuts.append(cut)
        yield subset, cut


def test(n, edges):
    assert len(edges) == len(set(edges)) and (0, 1) in edges
    assert all(sum(v in e for e in edges) == 5 for v in range(n))
    root_edges = sum(1 << i for i, e in enumerate(edges) if min(e) < 2)
    for side, cut in cut_rows(n, edges):
        assert cut.bit_count() >= 4
        if 1 < side.bit_count() < n - 1 and cut.bit_count() <= 5:
            assert not cut & root_edges
    sockets = [next(w for w in e if w != v) - 2 for v in (0, 1)
               for e in edges if v in e and e != (0, 1)]
    inside = [(u - 2, v - 2) for u, v in edges if min(u, v) >= 2]
    low = set()
    for side, cut in cut_rows(n - 2, inside):
        if cut.bit_count() > 3:
            continue
        contact = sum(1 << i for i, owner in enumerate(sockets) if side >> owner & 1)
        if contact.bit_count() == 4:
            low.add((min(contact, 255 ^ contact), cut.bit_count()))
    partitions = {contact for contact, _ in low}
    assert len(partitions) <= 1
    accepted = within = 0
    safe_pairs = set()
    for pairing in perfect_matchings(list(range(8))):
        wires = [(sockets[i], sockets[j]) for i, j in pairing]
        expected = (all(i != j for i, j in wires) and
                    all(any(((p >> a) ^ (p >> b)) & 1 for a, b in pairing)
                        for p in partitions))
        actual = all(cut.bit_count() >= 4 for _, cut in cut_rows(n - 2, inside + wires))
        assert actual == expected
        crossing = [(a, b) for a, b in pairing if (a < 4) != (b < 4)]
        if actual and len(crossing) == 2:
            safe_pairs.update(crossing)
        accepted += actual
        within += actual and all((a < 4) == (b < 4) for a, b in pairing)
    assert safe_pairs == {(a, b) for a in range(4) for b in range(4, 8)
                          if sockets[a] != sockets[b]}
    assert accepted >= 51 and within >= 8
    return len(set(sockets[:4]) & set(sockets[4:])), sorted(low), accepted, within


def two_banks(width):
    # Each bank is the square of a cycle. Its four root sockets go to distinct sites.
    size = 4 + width
    edges = {(0, 1)}
    for offset in (2, 2 + size):
        for i in range(size):
            for j in (1, 2):
                edges.add(tuple(sorted((offset + i, offset + (i + j) % size))))
        for i, root in enumerate((0, 0, 1, 1)):
            edges.add((root, offset + i))
    edges.update((2 + i, 2 + size + i) for i in range(4, size))
    return 2 + 2 * size, sorted(edges)


if __name__ == '__main__':
    complete = list(combinations(range(6), 2))
    left = (0, 2, 3, 4, 5)
    right = (1, 6, 7, 8, 9)
    bipartite = sorted(tuple(sorted((x, y))) for x in left for y in right)
    fixtures = [(6, complete), (10, bipartite), two_banks(2), two_banks(3)]
    results = [test(n, edges) for n, edges in fixtures]
    assert results[0] == (4, [], 60, 9)
    assert results[1] == (0, [], 105, 9)
    for width, (triangles, low, accepted, within) in zip((2, 3), results[2:]):
        assert triangles == 0 and {d for _, d in low} == {width}
        assert (accepted, within) == (96, 8)
    print('420 native closures, with triangle counts, low cuts and admissible counts:', results)
