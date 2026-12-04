"""Check the categorical transfer and an exact three-color-separated physical cell."""

from itertools import combinations, permutations, product

from verify_bipartite_six_cut import rank


CATEGORIES = tuple(product(range(3), range(2)))


def neighborhood(state):
    label, magnitude = state
    return {state} | {
        (other, 1 - magnitude) for other in range(3) if other != label
    }


def transports():
    for matching in permutations(range(3)):
        for switches in product(range(2), repeat=3):
            mapping = {
                (label, magnitude): (matching[label], magnitude ^ switches[label])
                for label, magnitude in CATEGORIES
            }
            yield mapping, matching, switches


def check_category_relations():
    no_return = 0
    for mapping, matching, switches in transports():
        closed = any(
            mapping[output] == start
            for start in CATEGORIES
            for output in neighborhood(start)
        )
        obstruction = all(bool(switches[i]) == (matching[i] == i) for i in range(3))
        assert closed != obstruction
        no_return += int(obstruction)
    return no_return


def check_multiple_colorings():
    colorings = list(permutations(range(3)))
    for size in (2, 3):
        for chosen in combinations(colorings, size):
            surviving = [
                (matching, switches) for _, matching, switches in transports()
                if all(
                    bool(switches[i]) == (matching[i] == colors[i])
                    for i in range(3) for colors in chosen
                )
            ]
            if size == 2 and all(chosen[0][i] != chosen[1][i] for i in range(3)):
                assert len(surviving) == 1 and surviving[0][1] == (0, 0, 0)
            else:
                assert not surviving


def check_quartic_reality():
    # Columns encode real off-diagonal entries and imaginary diagonal entries
    # of P. A row takes one imaginary part of V* P V using powers of i.
    coordinates = list(product(range(3), repeat=2))
    imag = (0, 1, 0, -1)
    constraints = [
        [imag[(-int(h == u) + int(h == k) + int(k == v)) % 4] for h, k in coordinates]
        for u, v in coordinates
    ]
    assert rank(constraints) == 7
    for step in (1, 2):
        assert all(
            sum(a for a, (h, k) in zip(row, coordinates) if (k - h) % 3 == step) == 0
            for row in constraints
        )


def category(word):
    for index, exceptional in enumerate(word):
        repeated = word[(index + 1) % 3]
        if exceptional == -2 * repeated % 5 and repeated == word[(index + 2) % 3]:
            return index, int(repeated in (2, 3))
    raise ValueError(word)


def check_cube():
    # Removing 000 and 111 leaves a hexagon. The missing bit identifies the
    # color of each port at its cap. Internal edges point to increasing masks.
    edges = [
        (v, v ^ (1 << bit))
        for v in range(1, 7)
        for bit in range(3)
        if v < (v ^ (1 << bit)) < 7
    ]
    assert len(edges) == 6
    counts = {}
    words = [w for w in product(range(1, 5), repeat=3) if sum(w) % 5 == 0]
    for values in product(range(1, 5), repeat=len(edges)):
        divergence = [0] * 8
        for (tail, head), value in zip(edges, values):
            divergence[tail] += value
            divergence[head] -= value
        incoming = tuple(divergence[1 << bit] % 5 for bit in range(3))
        outgoing = tuple(-divergence[7 ^ (1 << bit)] % 5 for bit in range(3))
        if incoming in words and outgoing in words:
            key = incoming, outgoing
            counts[key] = counts.get(key, 0) + 1
    row_sums = {sum(counts.get((x, y), 0) for y in words) for x in words}
    col_sums = {sum(counts.get((x, y), 0) for x in words) for y in words}
    assert len(words) == 12 and len(row_sums) == 1 and row_sums == col_sums
    required = {(x, y) for x in words for y in words if category(y) in neighborhood(category(x))}
    assert len(required) == 72 and required <= counts.keys()
    for x in words:
        label, magnitude = category(x)
        for other in range(3):
            if other == label:
                continue
            assert any((x, y) in counts and category(y) == (other, magnitude) for y in words)
            assert any((y, x) in counts and category(y) == (other, magnitude) for y in words)
        assert sum((x, y) in counts for y in words) >= 8
        assert sum((y, x) in counts for y in words) >= 8
    return row_sums.pop(), len(counts)


if __name__ == "__main__":
    exceptions = check_category_relations()
    check_multiple_colorings()
    check_quartic_reality()
    marginal, support = check_cube()
    print(f"Exactly {exceptions} of 48 categorical transports avoid every prescribed neighborhood.")
    print("All two- and three-coloring comparisons passed; quartic kernel has dimension two.")
    print(f"Cube marginal {marginal}; support {support}/144; all 72 prescribed entries positive.")
