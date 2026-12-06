"""Replay the integer four-connector table on all simultaneous row orbits."""

from array import array
from itertools import permutations, product
import json
from pathlib import Path

from verify_connected_seven_port import partitions


PAIRS = range(4)


def actions(words, blocks):
    word_index = {word: j for j, word in enumerate(words)}
    part_index = {part: j for j, part in enumerate(blocks)}
    scale = [tuple(i * pow(s, -1, 5) % 5 for i in range(5)) for s in range(1, 5)]
    word_actions = []
    part_actions = []
    for perm in permutations(PAIRS):
        for swaps in product(range(2), repeat=4):
            order = [2 * perm[i] + (end ^ swaps[i]) for i in PAIRS for end in range(2)]
            masks = [sum(((m >> pos) & 1) << j for j, pos in enumerate(order))
                     for m in range(256)]
            part_actions.append(array('H', (
                part_index[tuple(sorted(masks[b] for b in part))] for part in blocks)))
            indices = array('H')
            for w in words:
                units = scale[w[order[0]] - 1]
                indices.append(word_index[tuple(units[w[pos]] for pos in order)])
            word_actions.append(indices)
    return word_actions, part_actions


def pair_orbits(actions):
    """Enumerate least representatives in lexicographic order via stabilizers."""
    size = len(actions[0])
    for first in range(size):
        if any(g[first] < first for g in actions):
            continue
        stabilizer = [g for g in actions if g[first] == first]
        for second in range(size):
            if all(g[second] >= second for g in stabilizer):
                yield first, second


def coefficient_matrix(part_actions, scale, coarse, fine):
    blocks = len(part_actions[0])
    rows = [[0] * blocks for _ in range(blocks)]
    coefficients = {i: c * scale for i, c in coarse}
    assert all(i not in coefficients for i, _ in fine)
    coefficients.update(fine)
    count = 0
    for count, (a, b) in enumerate(pair_orbits(part_actions), start=1):
        c = coefficients.get(count - 1, 0)
        for g in part_actions:
            rows[g[a]][g[b]] = c
    assert count == 2616 and max(coefficients) < count
    return rows


def port_data(word):
    return tuple((word[2*i] + word[2*i+1]) % 5 for i in PAIRS), word[::2]


def compatible(left, right):
    af, av = left
    bf, bv = right
    return any(all((af[i] + k * bf[i]) % 5 == 0 and (av[i] + k * bv[i]) % 5 != 0
                   for i in PAIRS) for k in range(1, 5))


def active_partitions(words, blocks):
    block_ports = {b: [i for i in range(8) if b >> i & 1] for part in blocks for b in part}
    result = []
    for word in words:
        zeros = {b for b, ports in block_ports.items() if sum(word[j] for j in ports) % 5 == 0}
        result.append([j for j, part in enumerate(blocks) if all(b in zeros for b in part)])
    return result


def main():
    certificate = Path(__file__).with_name('four_connector_joint_table_certificate.json')
    data = json.loads(certificate.read_text())
    words = [(1, *tail) for tail in product(range(1, 5), repeat=7) if (1 + sum(tail)) % 5 == 0]
    blocks = [tuple(sorted(sum(1 << i for i in block) for block in part)) for part in partitions(8)]
    assert (len(words), len(blocks)) == (3277, 715)
    word_actions, part_actions = actions(words, blocks)
    matrix = coefficient_matrix(part_actions, data['coarse_unit'], data['coarse'], data['fine'])
    active = active_partitions(words, blocks)
    ports = list(map(port_data, words))
    previous = None
    zero = target = positive = 0
    for u, w in pair_orbits(word_actions):
        if u != previous:
            active_rows = [matrix[i] for i in active[u]]
            partial = [sum(row[j] for row in active_rows) for j in range(len(blocks))]
            previous = u
        value = sum(partial[j] for j in active[w])
        af, av = ports[u]
        bf, bv = ports[w]
        a_through, b_through = not any(af), not any(bf)
        a_magnitudes = len({x*x % 5 for x in av})
        b_units = sum(x in (1, 4) for x in bv)
        if (a_through and a_magnitudes != 1 or b_through and b_units != 2
                or compatible(ports[u], ports[w])):
            assert value == 0
            zero += 1
        elif a_through and b_through:
            assert value == data['cap_value'] > 0
            assert len({(g[u], g[w]) for g in word_actions}) == 48
            target += 1
        else:
            assert 2 * value > data['cap_value']
            positive += 1
    assert (zero, target, positive) == (1376, 1, 36292)
    print(f'{zero} zero orbits, {target} normalized ordinary orbit, {positive} other strictly positive orbits')


if __name__ == '__main__':
    main()
