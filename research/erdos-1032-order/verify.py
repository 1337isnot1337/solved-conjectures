"""Finite checks for the four-critical minimum-degree construction.

Only the standard library is needed. These are tests of the local graph
constructions and their interfaces. The proof handles unbounded parameters.
"""
from itertools import permutations, product

COLORS = frozenset(range(3))
ORDERS = tuple(permutations(COLORS))


def check_tables(k):
    """Find all proper colorings with the constant triangle fixed."""
    vertices = list(product(COLORS, repeat=k))
    neighbors = {u: [v for v in vertices if all(x != y for x, y in zip(u, v))]
                 for u in vertices}
    assigned = {(c,) * k: c for c in COLORS}
    found = set()

    def search():
        if len(assigned) == len(vertices):
            found.add(tuple(assigned[v] for v in vertices))
            return
        choices = [(COLORS - {assigned[w] for w in neighbors[v] if w in assigned}, v)
                   for v in vertices if v not in assigned]
        domain, v = min(choices, key=lambda pair: len(pair[0]))
        for color in domain:
            assigned[v] = color
            search()
            del assigned[v]

    search()
    assert found == {tuple(v[i] for v in vertices) for i in range(k)}
    return len(found)


def leaf_patterns(depth, address, root):
    """Project the actual list constraints onto the leaves, bottom up."""
    def visit(level, value):
        if level == depth:
            return {(value,)}
        options = []
        for bit in (0, 1):
            forbidden = 2 if bit == address[level] else 0
            child_patterns = set()
            for child in (0, 1):
                if COLORS - {value, child, forbidden}:
                    child_patterns.update(visit(level + 1, child))
            options.append(child_patterns)
        return {x + y for x in options[0] for y in options[1]}

    return visit(0, root)


def check_trees():
    count = 0
    for h in range(1, 4):
        for index, word in enumerate(product((0, 1), repeat=h)):
            for root in (0, 1):
                got = leaf_patterns(h, word, root)
                expected = {bits for bits in product((0, 1), repeat=2**h)
                            if bits[index] == root}
                assert got == expected
                count += len(got)
    return count


def check_block(left, right, expected):
    conflicts = {(i, j) for i, x in enumerate(left) for j, y in enumerate(right)
                 if x == y}
    assert conflicts == expected


def check_target(rows, columns, m, palette, fold=None, control=False):
    """Address every marked edge, including every control slot."""
    a, b, c = palette
    if fold is None:
        fold = tuple(range(m))
    assert columns == 1 or fold == tuple(range(m))
    assert not control or rows == columns == 1
    size = len(set(fold))
    count = 0
    for u, v, i, j in product(range(rows), range(columns),
                              range(size + int(control)), range(m)):
        special = i == size
        for x, y in product(range(rows), range(columns)):
            left = [c if special or (x == u and t == i) else a for t in range(size)]
            right = [(a if special else c) if y == v and t == j else b
                     for t in range(m)]
            for t in fold:
                pair = (a if special or (x == u and t == i) else c, b)
                assert left[t] not in pair
            for t in range(m):
                pair = (b if y == v and t == j else c, c if special else a)
                assert right[t] not in pair
            if control:
                left.append(a)
            expected = {(i, j)} if (x, y) == (u, v) else set()
            check_block(left, right, expected)
        count += 1
    return count


def check_control_banks():
    """Check other blocks in a special choice with the same control vertex."""
    for a, b, c in ORDERS:
        for special_slot, j in product(range(3), range(4)):
            for slot in range(3):
                right = [b] * 4
                if special_slot == slot:
                    right[j] = a
                check_block([c] * 4 + [a], right,
                            {(4, j)} if special_slot == slot else set())
                assert all(y != c for y in right)


def check_arrows():
    # In T, each node sees pins of the opposite default. Check a tree
    # edge and both possible locations of the one exception on the edge.
    for u, v, t in ORDERS:
        for x, y in [(u, v), (t, v), (u, t)]:
            assert x != y and x != v and y != u
        # In P the two ends of a subdivided edge have arbitrary colors
        # other than the subdivision color. The I outputs avoid all three
        # vertices at their respective destinations.
        for x, y in product((u, t), repeat=2):
            assert x != v and y != v and u != v

    # Across a row, every occupied position has a common exclusion.
    # A filler can avoid the incoming color and its block's right color.
    rows = 0
    for d0, d1, other in ORDERS:
        for right in product((d0, d1), repeat=3):
            for occupied in product((False, True), repeat=3):
                forbidden = {v for v, live in zip(right, occupied) if live}
                if len(forbidden) > 1:
                    continue
                signal = next(iter(forbidden), d0)
                assert signal in {d0, d1} and other not in right
                for d, live in zip(right, occupied):
                    allowed = COLORS - {d, signal}
                    assert allowed
                    if live:
                        assert allowed == COLORS - {d}
                rows += 1

    # A control can take any active color. Both incoming outputs for
    # each ordinary position use the same color in the preceding role.
    for x, incoming_l, incoming_r in product(COLORS, repeat=3):
        assert any(x != y and incoming_r != y and incoming_l != z and y != z
                   for y, z in product(COLORS, repeat=2))
    return rows


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("Normalized colorings of powers 1 through 4:",
          [check_tables(k) for k in range(1, 5)])
    print("Feasible leaf patterns with specified root and address:", check_trees())
    count = 0
    for palette in ORDERS:
        count += check_target(2, 2, 4, palette)
        count += check_target(1, 1, 4, palette, control=True)
        for size in (2, 3, 4):
            for fold in product(range(size), repeat=4):
                if len(set(fold)) == size:
                    count += check_target(1, 1, 4, palette, fold)
    print("Single-conflict edge tests:", count)
    check_control_banks()
    print("Compatible occupied-row patterns:", check_arrows())


if __name__ == "__main__":
    main()
