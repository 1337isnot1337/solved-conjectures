"""Check junction compositions on actual ternary current words."""

from itertools import product

from verify_two_forest_terminal_responses import cayley_graph, distances, join


def physical_words(edges, terminals):
    """Return outward currents on the listed terminals, in their given order."""
    size = max(terminals) + 1
    legs = [[i for i, v in enumerate(terminals) if v == u] for u in range(size)]
    rows = set()
    for currents in product((1, -1), repeat=len(edges)):
        balance = [0] * size
        for (u, v), value in zip(edges, currents):
            balance[u] += value
            balance[v] -= value
        choices = []
        for vertex, indices in enumerate(legs):
            choices.append([word for word in product((1, -1), repeat=len(indices))
                            if (balance[vertex] + sum(word)) % 3 == 0])
        for assignment in product(*choices):
            row = [0] * len(terminals)
            for indices, values in zip(legs, assignment):
                for i, value in zip(indices, values):
                    row[i] = value
            rows.add(tuple(row))
    return rows


def rank_mod_three(rows):
    basis = {}
    for original in rows:
        vec = [x % 3 for x in original]
        for i in range(len(vec)):
            value = vec[i]
            if not value:
                continue
            if i not in basis:
                basis[i] = [(value * x) % 3 for x in vec]
                break
            vec = [(x - value * y) % 3 for x, y in zip(vec, basis[i])]
    return len(basis)


def marked_spectra(rows):
    """Pack all physical choices into one bitset per ternary value."""
    rows = sorted(rows)
    width = len(rows[0])
    universe = (1 << len(rows)) - 1
    positive = [sum(1 << j for j, row in enumerate(rows) if row[i] == 1)
                for i in range(width)]
    levels = [(universe, 0, 0)]
    for plus in positive:
        minus = universe ^ plus
        levels += [tuple((old[(s-1) % 3] & plus) | (old[(s+1) % 3] & minus)
                         for s in range(3)) for old in levels]
    return [{s for s, values in enumerate(level) if values} for level in levels]


def check_small_physical_tree():
    # Each bag consists of one ordinary edge, with a paired interface sending
    # one current to each endpoint. Its boundary hypotheses can be tested
    # intrinsically; the small graph itself contains triangles.
    bag = physical_words([(0, 1)], [0, 1] + [0]*3 + [1]*3)
    for pins in product((1, -1), repeat=2):
        conditional = [row[2:] for row in bag if row[:2] == pins]
        assert conditional
        assert all(len(v) >= 2 for v in marked_spectra(conditional)[1:-1])
    assert rank_mod_three(bag) == 7
    bag_spectra = marked_spectra(bag)
    # Taking the four terminals of either native site gives its bridge.
    bank = sum(1 << i for i in [0, 2, 3, 4])
    for mask, spectrum in enumerate(bag_spectra[1:-1], 1):
        exceptional = mask.bit_count() in (1, 7) or mask in (bank, 255 ^ bank)
        assert spectrum == ({1, 2} if exceptional else {0, 1, 2})

    gate = physical_words([], [0]*5)
    for count in (1, 2):
        for pins in product((1, -1), repeat=count):
            conditional = [row[count:] for row in gate if row[:count] == pins]
            assert conditional
            assert all(len(v) >= 2 for v in marked_spectra(conditional)[1:-1])
    edges = [(0, 1), (2, 3)] + [(4, u) for u in range(4)]
    terminals = [u for u in range(4) for _ in range(3)] + [4]
    actual = physical_words(edges, terminals)
    assembled = set()
    for row in gate:
        left = [r[2:] for r in bag if r[:2] == tuple(-v for v in row[:2])]
        right = [r[2:] for r in bag if r[:2] == tuple(-v for v in row[2:4])]
        for a, b in product(left, right):
            assembled.add(a + b + (row[4],))
    assert assembled == actual
    assert rank_mod_three(actual) == len(terminals) - 1
    spectra = marked_spectra(actual)
    for mask, spectrum in enumerate(spectra[1:-1], 1):
        assert spectrum == ({1, 2} if mask.bit_count() in (1, 12) else {0, 1, 2})
    print(f'{len(actual)} genuine physical words, rank 12, '
          f'all {len(spectra)-2} proper binary markings checked.')


def check_triple_interface():
    edges = [(0, 1), (1, 2)]
    true_legs = [0]*3 + [1]*2 + [2]*3
    bag = physical_words(edges, [0, 1, 2] + true_legs)
    gate = physical_words([], [0]*5)
    assembled = set()
    for pins in product((1, -1), repeat=3):
        local = [row[3:] for row in bag if row[:3] == pins]
        complement = [row[3:] for row in gate if row[:3] == tuple(-v for v in pins)]
        assert local and complement
        assert all(len(v) >= 2 for v in marked_spectra(local)[1:-1])
        coherent = len(set(pins)) == 1
        assert len(complement) == (2 if coherent else 1)
        for a, b in product(local, complement):
            assembled.add(a+b)
    actual = physical_words(edges + [(3, u) for u in range(3)], true_legs + [3, 3])
    assert assembled == actual and rank_mod_three(actual) == 9
    spectra = marked_spectra(actual)
    for mask, spectrum in enumerate(spectra[1:-1], 1):
        assert spectrum == ({1, 2} if mask.bit_count() in (1, 9) else {0, 1, 2})
    print(f'{len(actual)} genuine words on the triple join, '
          f'all {len(spectra)-2} proper binary markings checked.')


def check_repeatable_bag():
    graph = cayley_graph()
    order = len(graph)
    chord = (0, 659)
    pair = (1, 489)
    triple = (2, 391, 433)
    assert len(set(chord + pair + triple)) == 7
    assert distances(graph, chord[0])[chord[1]] >= 8
    join(graph, *chord)
    # Check each new star in the graph already containing the preceding
    # additions. A cycle through its apex uses a path between two owners.
    for owners in (pair, triple):
        for i, u in enumerate(owners):
            depth = distances(graph, u)
            assert all(depth[v] >= 7 for v in owners[i+1:])
        junction = len(graph)
        graph.append(set())
        for u in owners:
            join(graph, junction, u)
    assert max(map(len, graph)) == 5
    print(f'{order}-site repeatable quartic bag with chord {chord}, '
          f'pair {pair}, triple {triple}.')


if __name__ == '__main__':
    check_small_physical_tree()
    check_triple_interface()
    check_repeatable_bag()
