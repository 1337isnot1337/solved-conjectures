"""Check every four-cycle contact pattern in FOUR.md, using the standard library."""

from itertools import combinations


def subsets(vertices):
    vertices = sorted(vertices)
    for size in range(len(vertices) + 1):
        for group in combinations(vertices, size):
            yield frozenset(group)


def independent(group, adjacent):
    return all(not adjacent(x, y) for x, y in combinations(group, 2))


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def check_cycle():
    # A graph defined by the two shores, and a circulant defined by its steps.
    def cycle_edge(x, y):
        return (x in "AB") != (y in "AB")

    def wagner_edge(i, j):
        return (i - j) % 8 in {1, 4, 7}

    table = {
        "": set(), "A": {0, 6}, "B": {1, 3}, "AB": {1, 3, 6},
        "C": {2, 4}, "D": {5, 7}, "CD": {2, 5, 7},
    }
    old = [s for s in subsets("ABCD") if independent(s, cycle_edge)]
    new = [s for s in subsets(range(8)) if independent(s, wagner_edge)]
    check(set(old) == set(map(frozenset, table)), "contact types")
    check(all(not all(wagner_edge(x, y) for x, y in combinations(t, 2))
              for t in combinations(range(8), 3)), "triangle in replacement")
    check(max(map(len, new)) == 3, "independence number")
    check({s for s in new if len(s) == 3} ==
          {frozenset((i, (i + 2) % 8, (i + 5) % 8)) for i in range(8)},
          "list of triples")
    for a, row in table.items():
        check(row in new, ("triangle with one outside vertex", a))
        for b, other in table.items():
            if set(a).isdisjoint(b):
                check(row.isdisjoint(other), ("triangle with two outside vertices", a, b))

    # Fix the outside part of an independent set. Repetitions and empty
    # contacts do not change either union. Optimize separately on both graphs.
    count = 0
    tight = 0
    for contacts in subsets(set(table) - {""}):
        old_blocked = set().union(*contacts)
        new_blocked = set().union(*(table[c] for c in contacts))
        before = max(len(s) for s in old if s.isdisjoint(old_blocked))
        after = max(len(s) for s in new if s.isdisjoint(new_blocked))
        check(after <= before + 1, (contacts, before, after))
        count += 1
        tight += after == before + 1
    print(f"Four-cycle: {count} contact families, {tight} tight, 8 independent triples.")


def check_separated(d):
    # Here the seven possible contacts for the first construction are
    # replaced by one empty type and d singleton types.
    def adjacent(x, y):
        return x[0] != y[0] and (x[1] != y[1] or x[1] == 0)

    added = [(side, i) for side in range(2) for i in range(d + 1)]
    free_sets = [s for s in subsets(added) if independent(s, adjacent)]
    for i in range(1, d + 1):
        check(not adjacent((0, i), (1, i)), ("twin edge", i))
    count = 0
    for blocked in subsets(range(1, d + 1)):
        before = d - len(blocked)
        after = max(len(s) for s in free_sets if all(i not in blocked for _, i in s))
        check(after <= before + 1, (d, blocked, before, after))
        count += 1
    check(len(added) - d - 1 == d + 1, ("net gain", d))
    return count


if __name__ == "__main__":
    check_cycle()
    total = sum(check_separated(d) for d in range(3, 8))
    print(f"Separated neighborhoods: {total} contact families in degrees 3 through 7.")
