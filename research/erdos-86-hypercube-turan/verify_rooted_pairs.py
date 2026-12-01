"""Verify the stationary three-label certificate using exact rational arithmetic."""

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path


CUBE_SIZE = 8
DIRECTIONS = (1, 2, 4)
ALLOWED = {(0, 1), (0, 2), (1, 0), (1, 1)}


def main():
    certificate = Path(__file__).with_name("rooted-pair-certificate.json")
    data = json.loads(certificate.read_text())
    cube_edges = [
        (vertex, vertex | direction)
        for direction in DIRECTIONS
        for vertex in range(CUBE_SIZE)
        if not vertex & direction
    ]
    sides = [Counter(), Counter()]
    rooted_counts = Counter()
    total_mass = total_edges = Fraction(0)

    for label_text, mass_text in data["cubes"]:
        labels = tuple(map(int, label_text))
        mass = Fraction(mass_text)
        assert len(labels) == CUBE_SIZE and set(labels) <= {0, 1, 2}
        assert mass > 0
        selected = {
            (lower, upper)
            for lower, upper in cube_edges
            if (labels[lower], labels[upper]) in ALLOWED
        }
        total_mass += mass
        total_edges += mass * len(selected)

        for first, second in combinations(DIRECTIONS, 2):
            fixed_direction, = set(DIRECTIONS) - {first, second}
            for bottom in (0, fixed_direction):
                left = bottom | first
                right = bottom | second
                top = left | second
                assert not {(bottom, left), (bottom, right), (left, top), (right, top)} <= selected

                face_type = (labels[bottom], *sorted((labels[left], labels[right])), labels[top])
                sides[int(bool(bottom))][face_type] += mass
                for root in (bottom, left, right, top):
                    first_type = 3 * bool(root & first) + labels[root ^ first]
                    second_type = 3 * bool(root & second) + labels[root ^ second]
                    rooted_counts[labels[root], first_type, second_type] += mass
                    rooted_counts[labels[root], second_type, first_type] += mass

    assert total_mass == 1
    assert sides[0] == sides[1]
    density = total_edges / len(cube_edges)
    assert density == Fraction(data["density"]) > Fraction(1, 2)

    denominator = data["denominator"]
    assert isinstance(denominator, int) and denominator > 0
    rank_one_sum = Counter()
    assert len(data["rooted"]) == 3
    for label, terms in enumerate(data["rooted"]):
        for vector, mass_text in terms:
            mass = Fraction(mass_text)
            assert len(vector) == 6 and all(isinstance(value, int) and value >= 0 for value in vector)
            assert sum(vector[:3]) == sum(vector[3:]) == denominator
            assert mass > 0
            for first, second in product(range(6), repeat=2):
                rank_one_sum[label, first, second] += mass * vector[first] * vector[second]

    assert rooted_counts == rank_one_sum
    print(f"Verified stationary square-free cube weights and rooted pair mixtures at density {density}.")


if __name__ == "__main__":
    main()
