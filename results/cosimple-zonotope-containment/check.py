"""Cross-check the finite grid in the proof of Blanco–Criado–Santos Question 1.17."""

from itertools import combinations, combinations_with_replacement, product
from math import gcd


def check(condition):
    if not condition:
        raise ValueError("The 3 by 5 half-side example failed a check.")


def negate(x):
    return (-x[0], -x[1])


def difference(x, y):
    return (x[0] - y[0], x[1] - y[1])


def main():
    box = set(product(range(-3, 4), range(-5, 6)))
    points = box - {(0, 0)}
    rows = {x for x in points if x > (0, 0)}
    check(len(rows) == 38 and {(1, 0), (0, 1)} <= rows)

    # Construct the quotient explicitly, in the basis given by non-unit rows.
    basis = sorted(rows - {(1, 0), (0, 1)})
    generators = {x: tuple(int(x == y) for y in basis) for x in basis}
    generators[1, 0] = tuple(-x[0] for x in basis)
    generators[0, 1] = tuple(-x[1] for x in basis)
    values = {x: x[0] + 7*x[1] for x in rows}
    check(len({abs(v) for v in values.values()} - {0}) == 38)
    for j in range(36):
        check(sum(values[x]*generators[x][j] for x in rows) == 0)

    # Enumerate unordered triples, retaining repetitions.
    triples = set()
    for x, y in combinations_with_replacement(points, 2):
        z = difference(negate(x), y)
        if z in points:
            triples.add(tuple(sorted((x, y, z))))
    counts = []
    for x in points:
        incident = [t for t in triples if x in t]
        counts.append(len(incident))
        for s, t in combinations(incident, 2):
            check(sum(min(s.count(y), t.count(y)) for y in set(s)) == 1)
    check(min(counts) >= 11)

    # Independently close under the two implications for F in Section 2.
    # One splitting with all differences in the box suffices. Alternatively,
    # take two splittings with four summands whose labels must be distinct.
    known = {(1, 0), (-1, 0), (0, 1), (0, -1)}
    stages = [len(known)]

    def distinct_labels(xs):
        return all(difference(x, y) in points for x, y in combinations(xs, 2))

    while known != points:
        new = set()
        for x in points - known:
            pairs = [(y, difference(x, y)) for y in known
                     if difference(x, y) in known and y < difference(x, y)]
            if any(distinct_labels((y, z, negate(x))) for y, z in pairs):
                new.add(x)
            elif any(distinct_labels(a + b) for a, b in combinations(pairs, 2)):
                new.add(x)
        check(new)
        known |= new
        stages.append(len(known))

    # Test every difference by counting its actual ordered representations.
    differences = {}
    for x, y in product(box, repeat=2):
        z = difference(x, y)
        differences[z] = differences.get(z, 0) + 1
    for (u, v), count in differences.items():
        check(count == (7 - abs(u))*(11 - abs(v)))
    rare = {z for z, count in differences.items() if count <= 2}
    check({(abs(u), abs(v)) for u, v in rare} == {(6, 10), (5, 10), (6, 9)})
    check(all(gcd(*z) > 1 for z in rare))

    print("Generators:", len(rows), "dimension:", len(basis))
    print("Triples:", len(triples), "minimum through a signed point:", min(counts))
    print("Closure sizes:", *stages)
    print("Differences with at most two representations:", len(rare), "primitive: 0")


if __name__ == "__main__":
    main()
