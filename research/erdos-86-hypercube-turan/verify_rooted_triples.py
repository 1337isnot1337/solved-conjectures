"""Check the rooted triple upper-bound certificate with integer arithmetic."""

import json
from collections import Counter
from itertools import combinations, product
from math import factorial, lcm, prod
from pathlib import Path

from verify_rooted_pairs import ALLOWED, CUBE_SIZE, DIRECTIONS


def falling(value, count):
    return prod(value - offset for offset in range(count))


def main():
    data = json.loads(Path(__file__).with_name("rooted-triple-dual.json").read_text())
    scale = data["scale"]
    bound = data["edge_bound"]
    assert scale > 0 and bound == 6 * scale

    face_prices = {tuple(face): value for face, value in data["face_balance"]}
    triple_prices = [
        {tuple(types): value for types, value in entries}
        for entries in data["rooted_triples"]
    ]
    edges = [
        (x, x | i) for x in range(CUBE_SIZE) for i in DIRECTIONS if not x & i
    ]
    faces = []
    for i, j in combinations(DIRECTIONS, 2):
        fixed_direction, = set(DIRECTIONS) - {i, j}
        for bottom in (0, fixed_direction):
            vertices = (bottom, bottom | i, bottom | j, bottom | i | j)
            faces.append((vertices, 1 if bottom == 0 else -1))

    cube_checks = 0
    for labels in product(range(3), repeat=CUBE_SIZE):
        selected = {(x, y) for x, y in edges if (labels[x], labels[y]) in ALLOWED}
        if any(
            {(bottom, left), (bottom, right), (left, top), (right, top)} <= selected
            for (bottom, left, right, top), _ in faces
        ):
            continue

        estimate = bound
        for (bottom, left, right, top), sign in faces:
            face_type = (labels[bottom], *sorted((labels[left], labels[right])), labels[top])
            estimate += sign * face_prices.get(face_type, 0)
        for root in range(CUBE_SIZE):
            types = tuple(sorted(3 * bool(root & i) + labels[root ^ i] for i in DIRECTIONS))
            estimate += triple_prices[labels[root]].get(types, 0)
        assert estimate >= scale * len(selected), labels
        cube_checks += 1

    population = data["population"]
    assert population >= 3
    compositions = [
        (a, b, population - a - b)
        for a in range(population + 1)
        for b in range(population + 1 - a)
    ]
    common = lcm(*(falling(population, u) * falling(population, 3 - u) for u in range(4)))
    population_checks = 0
    for up, down in product(compositions, repeat=2):
        counts = up + down
        for prices in triple_prices:
            expectation = 0
            for types, value in prices.items():
                multiplicities = Counter(types)
                upward = sum(kind < 3 for kind in types)
                denominator = falling(population, upward) * falling(population, 3 - upward)
                orderings = 6 // prod(factorial(count) for count in multiplicities.values())
                numerator = prod(falling(counts[kind], count) for kind, count in multiplicities.items())
                expectation += value * orderings * numerator * (common // denominator)
            assert expectation <= 0, (up, down, prices)
            population_checks += 1

    print(f"Verified {cube_checks} square-free cubes and {population_checks} rooted population inequalities.")


if __name__ == "__main__":
    main()
