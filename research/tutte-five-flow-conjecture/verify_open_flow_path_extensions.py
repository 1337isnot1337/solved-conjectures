"""Verify rational lower bounds for opening a path on marked five-flow ports."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

from verify import balanced, partitions


# Each tuple gives the mass bound, nonzero dual row weights, and a primal
# column vector attaining the bound in the cone of nonnegative responses.
CERTIFICATES = {
    4: (1, {}, {2: 1}),
    5: (
        "5/7",
        {4: "50/7", 5: "10/7"},
        {0: -1, 1: 2},
    ),
    6: (
        "2/5",
        {2: "78/5", 3: "6/5", 4: "18/5", 7: "21/5", 14: 12,
         15: 6, 17: "54/5", 21: "42/5", 22: "18/5", 25: "18/5"},
        {0: 7, 1: -3, 2: -2, 3: 1, 4: -2, 6: 3, 7: 1, 8: 3,
         9: -5, 10: 4, 11: -2},
    ),
    7: (
        "1/6",
        {0: "203/34", 7: "546/17", 9: "294/17", 15: "441/17",
         16: "7/17", 18: "133/17", 26: "602/17", 32: 21, 42: "294/17",
         44: "721/17", 45: "343/17", 49: "616/17", 51: "147/17",
         52: "217/17", 55: "686/17", 60: "385/17"},
        {0: 7, 2: -9, 3: 1, 4: -5, 5: -7, 6: 3, 7: -10, 8: 3, 11: 6,
         13: -1, 14: 2, 15: 2, 16: 5, 17: 1, 18: 9, 19: 5},
    ),
}


def has_extension(word):
    partial = 0
    visited = {partial}
    for current in word:
        partial = (partial + current) % 5
        visited.add(partial)
    return len(visited) < 5


def orbit_matrix(arity):
    symmetries = [
        tuple((start + step * i) % arity for i in range(arity))
        for start in range(arity) for step in (1, -1)
    ]

    def canonical_word(word):
        images = []
        for order in symmetries:
            scale = pow(word[order[0]], -1, 5)
            images.append(tuple(word[i] * scale % 5 for i in order))
        return min(images)

    multiplicities = Counter()
    for suffix in product(range(1, 5), repeat=arity - 1):
        word = (1,) + suffix
        if sum(word) % 5:
            continue
        representative = canonical_word(word)
        assert has_extension(word) == has_extension(representative)
        multiplicities[representative] += 1

    partition_orbits = defaultdict(list)
    for part in partitions(range(arity)):
        if any(len(block) == 1 for block in part):
            continue
        representative = min(
            tuple(sorted(tuple(sorted(order[i] for i in block)) for block in part))
            for order in symmetries
        )
        partition_orbits[representative].append(part)

    words = sorted(multiplicities)
    columns = [partition_orbits[key] for key in sorted(partition_orbits)]
    rows = [[sum(balanced(word, part) for part in orbit) for orbit in columns]
            for word in words]
    return rows, [multiplicities[word] for word in words], list(map(has_extension, words))


def verify(arity, certificate):
    bound, dual, primal = certificate
    bound = Fraction(bound)
    rows, multiplicities, good = orbit_matrix(arity)
    weights = [Fraction(dual.get(i, 0)) for i in range(len(rows))]
    assert min(weights) >= 0
    for column in zip(*rows):
        surplus = sum((g - bound) * m * a for g, m, a in zip(good, multiplicities, column))
        assert surplus == sum(d * a for d, a in zip(weights, column))

    response = [sum(a * primal.get(j, 0) for j, a in enumerate(row)) for row in rows]
    assert min(response) >= 0
    total = sum(m * a for m, a in zip(multiplicities, response))
    retained = sum(m * a for g, m, a in zip(good, multiplicities, response) if g)
    assert total > 0 and retained == bound * total
    print(f"{arity} ports, {len(rows)} word orbits, {len(rows[0])} partition orbits, bound {bound}")


if __name__ == "__main__":
    for arity, certificate in CERTIFICATES.items():
        verify(arity, certificate)
