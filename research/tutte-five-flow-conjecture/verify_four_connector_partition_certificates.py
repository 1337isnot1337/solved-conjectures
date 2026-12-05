"""Exact sharp bound for either bank in the nonnegative partition cone."""

import json
from itertools import permutations, product
from pathlib import Path

from verify_connected_seven_port import partitions


def symmetries():
    for order in permutations(range(4)):
        for flips in product((0, 1), repeat=4):
            yield tuple(2 * port + (half ^ flip)
                        for port, flip in zip(order, flips)
                        for half in (0, 1))


def partition_action(partitions_list):
    index = {part: i for i, part in enumerate(partitions_list)}
    actions = []
    for perm in symmetries():
        block_images = {block: tuple(sorted(perm[i] for i in block))
                        for block in {b for part in partitions_list for b in part}}
        actions.append([index[tuple(sorted(block_images[b] for b in part))]
                        for part in partitions_list])
    return actions


def calculate_matches(states, representatives, support):
    """List full (unprojectivized) compatible words of the opposite bank."""
    index = {w: i for i, w in enumerate(states)}
    by_state = [[] for _ in states]
    for case in representatives:
        for j in support[case]:
            by_state[j].append(case)
    counts = {case: [0] * len(states) for case in representatives}
    for j, word in enumerate(states):
        options = []
        for x, y in zip(word[::2], word[1::2]):
            options.append([(a, (x + y - a) % 5) for a in range(1, 5)
                            if a != x and (x + y - a) % 5])
        for row in product(*options):
            inverse = pow(row[0][0], -1, 5)
            key = tuple(inverse * value % 5 for pair in row for value in pair)
            for case in by_state[index[key]]:
                counts[case][j] += 1
    return counts


def main():
    data = json.loads(Path(__file__).with_name(
        "four_connector_partition_certificates.json").read_text())
    witnesses = {item["partition"]: item for item in data}
    parts = partitions(8)
    states = [(1, *tail) for tail in product(range(1, 5), repeat=7)
              if (1 + sum(tail)) % 5 == 0]
    cap = {i for i, row in enumerate(states)
           if all(x + y == 5 for x, y in zip(row[::2], row[1::2]))}
    blocks = {b for part in parts for b in part}
    balanced = {b: {i for i, row in enumerate(states)
                    if sum(row[j] for j in b) % 5 == 0} for b in blocks}
    support = [set.intersection(*(balanced[b] for b in part)) for part in parts]
    actions = partition_action(parts)
    representatives = sorted({min(row[i] for row in actions) for i in range(len(parts))})
    cases = [i for i in representatives if cap & support[i]]
    assert (len(states), len(cap), len(parts), len(actions)) == (3277, 64, 715, 384)
    assert len(representatives) == 23 and len(cases) == 19
    assert set(cases) == set(witnesses) and len(data) == len(cases)
    matches = calculate_matches(states, cases, support)
    total_columns = total_positive = 0
    for case in cases:
        cert = witnesses[case]
        denominator = cert["denominator"]
        assert type(denominator) is int and denominator > 0
        cap_count = len(support[case] & cap)
        count = matches[case]
        assert sum(count[j] for j in cap) == 81 * cap_count
        weights = [denominator * (64 * value - 81 * cap_count * (i in cap))
                   for i, value in enumerate(count)]
        for state, weight in cert["terms"]:
            assert type(state) is int and 0 <= state < len(states)
            assert type(weight) is int and weight > 0
            weights[state] -= weight
            total_positive += 1
        stabilizer = [a for a in actions if a[case] == case]
        residuals = {}
        for col, sites in enumerate(support):
            key = min(action[col] for action in stabilizer)
            residuals[key] = residuals.get(key, 0) + sum(weights[j] for j in sites)
        assert all(value == 0 for value in residuals.values()), case
        total_columns += len(residuals)
    print(f"{len(cases)}/{len(representatives)} partition types have positive cap count.")
    print(f"{total_columns} orbit-column identities, {total_positive} positive terms.")
    print("Sharp four-connector fraction 81/256 verified exactly.")


if __name__ == "__main__":
    main()
