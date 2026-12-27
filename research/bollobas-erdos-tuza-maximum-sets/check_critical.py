"""Finite checks for the dense critical graph reduction in CRITICAL.md.

Run with Python 3.11 or later, without -O. No external libraries.
"""
from itertools import combinations, product


def check_rows():
    cases = 0
    for length in range(3, 8):
        for q in range(2, 5):
            for labels in product(range(-1, q), repeat=length):
                selected = [(i, u) for i, u in enumerate(labels) if u != -1]
                if not selected:
                    continue
                allowed = sum(
                    len({(u + (i == j)) % q for i, u in selected}) == 1
                    for j in range(length)
                )
                assert len(selected) + allowed <= length + 1
                if len(selected) == 1:
                    assert allowed == length
                cases += 1
            # Two vertices in one row of G prohibit the entire other array.
            for i, j in product(range(length), repeat=2):
                assert len({(u + (i == j)) % q for u in range(q)}) == q
    return cases


def check_graph(n, edges, a, t):
    """Build the graph with one representative per clique part.

    For within-part tests, add a second representative per part. The
    witnesses do not depend on the number of representatives.
    """
    length = a - 1
    q = (n + length - 1) // length
    pairs = list(combinations(range(t), 2))
    vertices = [("G", (), *divmod(i, q)) for i in range(n)]
    vertices += [
        (side, pair, i, u)
        for side, pair, i, u in product("AB", pairs, range(length), range(q))
    ]
    core = len(vertices)
    vertices += [("X", (), i, u) for i, u in product(range(t), range(2))]
    # Store the complementary graph as adjacency masks.
    masks = [0] * len(vertices)
    for x, y in combinations(range(len(vertices)), 2):
        s, p, i, u = vertices[x]
        r, w, j, v = vertices[y]
        if r == "X":
            compatible = s in ("A", "B") and j in p
        elif r == s == "G":
            compatible = (x, y) not in edges
        elif (r, w) == (s, p):
            compatible = i != j
        elif (s, r) == ("G", "A") or (
            (s, r) == ("A", "B") and not set(p).intersection(w)
        ):
            compatible = v == (u + (i == j)) % q
        else:
            compatible = False
        if compatible:
            masks[x] |= 1 << y
            masks[y] |= 1 << x

    def contains(bits, k):
        if not k:
            return True
        while bits.bit_count() >= k:
            pivot = bits & -bits
            bits ^= pivot
            if contains(bits & masks[pivot.bit_length() - 1], k - 1):
                return True
        return False

    assert contains((1 << n) - 1, a)
    assert not contains((1 << len(vertices)) - 1, a + 1)
    tested = 0
    for y in range(core, len(vertices)):
        for x in range(y):
            if not masks[x] & (1 << y):
                assert contains(masks[x] & masks[y], a - 1)
                tested += 1
    for x in range(core):
        missed_parts = {
            vertices[y][2] for y in range(core, len(vertices)) if masks[x] & (1 << y)
        }
        assert len(missed_parts) <= 2
    return tested


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("Nonempty row assignments checked", check_rows())
    # Edgeless on four vertices, a single edge on five, three disjoint
    # edges on seven, and the cycle of length ten.
    examples = [
        (4, set(), 4),
        (5, {(1, 3)}, 4),
        (7, {(0, 1), (2, 3), (4, 5)}, 4),
        (10, {(i, i + 1) for i in range(9)} | {(0, 9)}, 5),
    ]
    tests = sum(check_graph(*example, t) for example in examples for t in (4, 5))
    print("Graphs checked", 2 * len(examples))
    print("Clique-incident edge witnesses checked", tests)
