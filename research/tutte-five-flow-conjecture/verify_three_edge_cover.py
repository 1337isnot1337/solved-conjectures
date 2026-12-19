#!/usr/bin/env python3
"""Exact linear certificate for three shifted edges in a graph double cover."""

from collections import defaultdict
from itertools import product
from math import gcd

from verify_connected_seven_port import indicator, partitions


def primitive(form):
    """Represent a linear functional up to nonzero scaling."""
    first = next((value for value in form if value), 0)
    if not first:
        return tuple(form)
    divisor = gcd(*form) * (1 if first > 0 else -1)
    return tuple(value // divisor for value in form)


def restrict_zero(forms, index):
    """Eliminate one variable from every functional using forms[index] = 0."""
    equation = forms[index]
    if not any(equation):
        return forms
    pivot = min((j for j, value in enumerate(equation) if value),
                key=lambda j: abs(equation[j]))
    factor = equation[pivot]
    columns = [j for j in range(len(equation)) if j != pivot]
    result = []
    for row in forms:
        scale = row[pivot]
        result.append(primitive([factor * row[j] - scale * equation[j]
                                 for j in columns]))
    return result


def exclude(forms, pairs, required, aligned_indices):
    """Count the cases or raise if one permits every required form to survive."""
    if any(not any(forms[i]) for i in required):
        return 1
    first = {}
    reps = [first.setdefault(row, i) for i, row in enumerate(forms)]
    required_reps = {reps[i] for i in required}
    neighbors = defaultdict(set)
    forced_zero = set()
    for left, right in pairs:
        if not any(forms[left]) or not any(forms[right]):
            continue
        i, j = reps[left], reps[right]
        neighbors[i].add(j)
        neighbors[j].add(i)
        if i == j or j in required_reps:
            forced_zero.add(i)
        if i in required_reps:
            forced_zero.add(j)
    if forced_zero & required_reps:
        return 1
    if forced_zero:
        for index in sorted(forced_zero):
            forms = restrict_zero(forms, index)
        return 1 + exclude(forms, pairs, required, aligned_indices)
    if not neighbors:
        raise AssertionError("All reverse pairs have a zero and all three sums can survive.")

    # Branch order affects runtime only. The two branches together exhaust all cases.
    def priority(i):
        return (len(neighbors[i]), i in aligned_indices, -sum(map(bool, forms[i])), -i)

    index = max(neighbors, key=priority)
    left = exclude(restrict_zero(forms, index), pairs, required, aligned_indices)
    for other in sorted(neighbors[index]):
        forms = restrict_zero(forms, other)
    right = exclude(forms, pairs, required | {index}, aligned_indices)
    return 1 + left + right


def main():
    states = [(1, *tail) for tail in product(range(1, 5), repeat=5)
              if (1 + sum(tail)) % 5 == 0]
    columns = partitions(6)
    values = [[indicator(row, partition) for partition in columns] for row in states]
    aligned = [[i for i, row in enumerate(states) if (row[j] + row[j + 3]) % 5 == 0]
               for j in range(3)]
    # Make the sums in the original common coordinates, before rescaling any rows.
    sums = [[sum(values[i][k] for i in indices) for k in range(len(columns))]
            for indices in aligned]
    forms = [primitive(row) for row in values + sums]
    reverse = []
    for row in states:
        inverse = pow(row[3], -1, 5)
        reverse.append(states.index(tuple(x * inverse % 5 for x in row[3:] + row[:3])))
    assert all(reverse[j] == i for i, j in enumerate(reverse))
    fixed = [i for i, j in enumerate(reverse) if i == j]
    pairs = [(i, j) for i, j in enumerate(reverse) if i < j]
    assert (len(states), len(columns), len(fixed), len(pairs)) == (205, 41, 19, 93)
    for i in fixed:
        forms = restrict_zero(forms, i)
    required = set(range(len(states), len(states) + 3))
    nodes = exclude(forms, pairs, required, set().union(*aligned))
    print(f"All {nodes} cases close by exact integer elimination.")
    print("Disjoint reverse support forces a matched-coordinate sum to vanish.")


if __name__ == "__main__":
    main()
