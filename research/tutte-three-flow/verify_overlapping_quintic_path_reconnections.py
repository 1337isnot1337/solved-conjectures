"""Check overlapping eight-socket supports via one common eleven-socket tensor."""

from collections import Counter
from itertools import combinations

from realize_three_connected_support import realize
from verify_euler_word_matching_parity import perfect_matchings


def mask(labels):
    return sum(1 << i for i in labels)


def rows_bits(indices):
    return sum(1 << i for i in indices)


def main():
    # Bit 10 is the distinguished positive socket for each projective row.
    distinguished = 1 << 10
    rows = [row for row in range(1 << 11)
            if row & distinguished and (2 * row.bit_count() - 11) % 3 == 0]
    pairs = [3 << (2*i) for i in range(5)]
    ends = [mask(labels) for labels in combinations(range(11), 4)]
    hit = {a: rows_bits(i for i, row in enumerate(rows) if (a & row).bit_count() != 2)
           for a in ends}
    paths = {(a, b): hit[a] & hit[b] for a, b in combinations(sorted(ends), 2) if not a & b}
    assert len(rows) == 341 and len(paths) == 5775
    unions = {a | b for a, b in combinations(pairs, 2)}
    outer = {pairs[i] | pairs[(i+1) % 5] for i in range(5)}
    inner = unions - outer
    pet = [(a, b) for a, b in paths if a in unions and b in unions]
    outer_edges = [(a, b) for a, b in pet if a in outer and b in outer]
    inner_edges = [(a, b) for a, b in pet if a in inner and b in inner]
    spoke = {b: next((u, v) for u, v in pet if b in (u, v) and (u in outer or v in outer))
             for b in inner}
    assert len(pet) == 15 and len(outer_edges) == len(inner_edges) == len(spoke) == 5

    possibles = (1 << len(rows)) - 1
    for edge in outer_edges:
        possibles &= ~paths[edge]
    model = 0
    exceptional = 0
    for i, row in enumerate(rows):
        n_equal = sum((row & p).bit_count() != 1 for p in pairs)
        if n_equal == 1:
            model |= 1 << i
        if possibles & (1 << i) and n_equal == 5:
            exceptional |= 1 << i
    assert possibles == model | exceptional
    assert model.bit_count() == 80 and exceptional.bit_count() == 5
    assert set(pet) == {edge for edge, states in paths.items() if not states & model}
    for a, b in inner_edges:
        first = possibles & paths[spoke[a]]
        second = possibles & paths[spoke[b]]
        assert first.bit_count() == second.bit_count() == 1
        assert not first & second
        assert possibles & paths[a, b] == first | second

    # Open the two distinct endpoint punctures in every failed reconnection.
    for a, c in pet:
        for endpoint in (a, c):
            projected = set()
            expected_pairs = [p for p in pairs if not(p & endpoint)]
            complement = ((1 << 11)-1) ^ endpoint
            for i, row in enumerate(rows):
                if not (model & hit[endpoint] & (1 << i)):
                    continue
                current = (2 * (row & endpoint).bit_count() - 4) % 3
                assert current == 2  # opposite the fixed distinguished sign
                projected.add(row & complement)
            assert len(projected) == 8
            assert all((row & p).bit_count() == 1 for row in projected for p in expected_pairs)

    # A fixed quintic cap closes exactly three ordinary pairs of sockets.
    # Precompute their compatibility independently of the path tests.
    opposite = {(a, b): rows_bits(i for i, row in enumerate(rows)
                                  if bool(row & (1 << a)) != bool(row & (1 << b)))
                for a, b in combinations(range(11), 2)}
    counts = []
    for six in combinations(range(11), 6):
        for matching in perfect_matchings(list(six)):
            states = model
            for ab in matching:
                states &= opposite[ab]
            counts.append(states.bit_count())
    assert len(counts) == 6930 and min(counts) == 4
    patterns = [tuple(1 if row & (1 << i) else -1 for i in range(11))
                for j, row in enumerate(rows) if model & (1 << j)]
    fragment = realize(11, patterns)
    owners = fragment["port_owners"]
    degrees = Counter(owners)
    edges = {tuple(sorted(edge)) for edge in fragment["edges"]}
    assert len(set(owners)) == 11 and len(edges) == len(fragment["edges"])
    for a, b in edges:
        assert a != b
        degrees[a] += 1
        degrees[b] += 1
    assert len(degrees) == fragment["vertex_count"] and set(degrees.values()) == {5}
    print("All 5775 labelled paths checked. A five-cycle leaves 80 ordinary and "
          "5 exceptional projective rows. Five physical count identities hold row by row.")
    print("All 30 adjacent puncture projections have the four-wire support. "
          "The 6930 quintic caps accept at least four projective traces apiece.")
    print(f"Constructed simple quintic exterior: {len(degrees)} vertices, "
          f"{len(edges)} ordinary edges and {len(owners)} distinct owners.")


if __name__ == "__main__":
    main()
