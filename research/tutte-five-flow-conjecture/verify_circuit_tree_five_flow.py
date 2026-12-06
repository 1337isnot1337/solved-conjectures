"""Check the complete boundary relation of small trees of even circuits."""

from itertools import permutations, product


def cycle_differences(length):
    """External changes forced by all possible physical nonzero circuit currents."""
    changes = set()
    for edges in product(range(1, 5), repeat=length):
        change = tuple((edges[i - 1] - edges[i]) % 5 for i in range(length))
        if all(change):
            changes.add(change)
    return changes


def full_relation_differences(cycles, contacts):
    sites = [(c, i) for c, size in enumerate(cycles) for i in range(size)]
    internal = {site for contact in contacts for site in contact}
    external = [site for site in sites if site not in internal]
    changes = set()
    for circuit_changes in product(*(cycle_differences(n) for n in cycles)):
        def at(site):
            return circuit_changes[site[0]][site[1]]

        if all((at(left) + at(right)) % 5 == 0 for left, right in contacts):
            changes.add(tuple(at(site) for site in external))
    return changes


def fiber_triangles():
    triangles = {}
    for s in range(5):
        fiber = tuple(a for a in range(1, 5) if (s - a) % 5)
        covered = set()
        for perm in permutations(fiber):
            if all((v - u) % 5 not in (0, 1) for u, v in zip(fiber, perm)):
                covered.update(zip(fiber, perm))
        for a in fiber:
            triangles[s, a] = next(
                (a, b, c) for b, c in permutations(fiber, 2)
                if {(a, b), (b, c), (c, a)} <= covered)
    return triangles


def check_block(cycles, contacts, pairs):
    changes = full_relation_differences(cycles, contacts)
    n = 2 * len(pairs)
    assert all(len(d) == n and sum(d) % 5 == 0 for d in changes)
    assert all(tuple((-a) % 5 for a in d) in changes for d in changes)
    triangles = fiber_triangles()
    for state in product(range(1, 5), repeat=n):
        rows = [list(state) for _ in range(3)]
        for i, j in pairs:
            s = (state[i] + state[j]) % 5
            for row, a in zip(rows, triangles[s, state[i]]):
                row[i], row[j] = a, (s - a) % 5
        for left, right in zip(rows, rows[1:] + rows[:1]):
            difference = tuple((b - a) % 5 for a, b in zip(left, right))
            assert difference in changes
    return len(changes), 4 ** n


def main():
    fixtures = (
        ((4,), (), ((0, 1), (2, 3))),
        ((6,), (), ((0, 1), (2, 3), (4, 5))),
        ((4, 4), (((0, 1), (1, 0)),), ((0, 3), (1, 2), (4, 5))),
    )
    count = states = 0
    for cycles, contacts, pairs in fixtures:
        moves, rows = check_block(cycles, contacts, pairs)
        count += moves
        states += rows
    print(f"{len(fixtures)} physical circuit blocks; {count} distinct boundary "
          f"changes over fixtures; permutation triangles verified at {states} states")


if __name__ == "__main__":
    main()
