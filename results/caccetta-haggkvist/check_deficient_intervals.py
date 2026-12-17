"""Small exact checks for deficient-in-neighborhoods.md. Run with Python 3."""

from itertools import combinations


def check_recurrence():
    accepted = []
    for length in range(4, 102):
        row = [0, 1]
        while len(row) < length:
            row.append(1 - row[-2] - row[-1])
        # Reverse arcs must agree with the row read backwards.
        if any(row[length - d] != row[d - 2] for d in range(2, length)):
            continue
        accepted.append(length)
        k = length // 3
        assert {i * k % length for i, x in enumerate(row) if x} == set(range(1, k + 1))
    assert accepted == list(range(4, 102, 3))


def check(k):
    length = 3 * k + 1
    all_vertices = set(range(length))

    def shift(vertices, d):
        return {(v + d) % length for v in vertices}

    def interval(a, size):
        return shift(range(size), a)

    def clique(vertices):
        return all(min(j - i, length - j + i) <= k
                   for i, j in combinations(sorted(vertices), 2))

    expected = {frozenset(interval(i, k)) for i in all_vertices}
    if length % 2 == 0:
        expected.update(frozenset(range(i, length, 2)) for i in (0, 1))
    attachments = set()
    tight = 0
    for mask in range(1, 1 << length):
        subset = {i for i in all_vertices if mask & (1 << i)}
        # Test (4) directly, without detecting runs.
        missing = shift(subset, k)
        incoming = all_vertices - subset - missing
        if not subset & missing and all(
            not shift(subset, d) & incoming for d in range(1, k + 1)
        ):
            attachments.add(frozenset(subset))
        # The set here is B, the vertices pointing to a target in the full graph.
        expanded = set().union(*(interval(i - k, k + 1) for i in subset))
        if len(expanded) != 2 * len(subset):
            continue
        tight += 1
        closed = all_vertices - expanded
        assert not closed or any(closed == interval(i, len(closed)) for i in closed)
        assert len(closed) <= k + 1 and clique(closed)
        if clique(subset):
            assert len(subset) <= k
    assert attachments == expected
    for i in all_vertices:
        for j in all_vertices - {i}:
            forbidden = bool(interval(j + 1, k) & interval(i - k, k + 1))
            assert forbidden == ((j - i) % length > k)
    print(f"k={k}, order={length}, attachments={len(attachments)}, tight sets={tight}")


if __name__ == "__main__":
    check_recurrence()
    for step in range(1, 5):
        check(step)
