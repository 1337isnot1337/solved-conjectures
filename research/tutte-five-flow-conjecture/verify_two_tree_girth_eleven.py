"""Check the 33-port girth-eleven coefficient using exact small integers in NumPy."""

from collections import deque
from itertools import combinations, permutations, product
from math import comb, prod

import numpy as np


# Each pair contracts two current tensors; append their result after removing both.
PATH = (
    (62, 63), (61, 62), (0, 1), (59, 60), (16, 59), (16, 17), (56, 57),
    (47, 48), (47, 55), (20, 21), (52, 53), (51, 52), (36, 37), (20, 50),
    (0, 35), (47, 48), (46, 47), (15, 16), (15, 16), (43, 44), (42, 43),
    (37, 38), (36, 41), (39, 40), (12, 13), (12, 38), (28, 29), (27, 36),
    (34, 35), (33, 34), (30, 31), (30, 32), (0, 1), (29, 30), (28, 29),
    (26, 27), (25, 27), (0, 26), (24, 25), (11, 12), (10, 23), (9, 22),
    (20, 21), (3, 4), (2, 19), (2, 3), (16, 17), (15, 16), (0, 1),
    (13, 14), (2, 3), (2, 12), (2, 3), (9, 10), (2, 3), (2, 8), (6, 7),
    (5, 6), (2, 3), (2, 4), (0, 1), (1, 2), (0, 1),
)


def owners(order):
    # First two leaves share the initial cherry; the additional root is last.
    vertices = {leaf: max(0, position - 1) for position, leaf in enumerate(order)}
    return [vertices[leaf] for leaf in range(len(order))] + [len(order) - 2]


def graph_girth(left_order, right_order):
    size = len(left_order)
    spine = size - 1
    adjacency = [[] for _ in range(2 * spine + size + 1)]

    def add(u, v):
        adjacency[u].append(v)
        adjacency[v].append(u)

    for base in (0, spine):
        for i in range(spine - 1):
            add(base + i, base + i + 1)
    for label, (a, b) in enumerate(zip(owners(left_order), owners(right_order))):
        port = 2 * spine + label
        add(a, port)
        add(spine + b, port)
    best = len(adjacency) + 1
    for root in range(len(adjacency)):
        queue = deque([(root, -1)])
        distance = {root: 0}
        while queue:
            current, parent = queue.popleft()
            for nxt in adjacency[current]:
                if nxt == parent:
                    continue
                if nxt in distance:
                    best = min(best, distance[current] + distance[nxt] + 1)
                else:
                    distance[nxt] = distance[current] + 1
                    queue.append((nxt, current))
    return best


def low_cut_profile(left_order, right_order):
    # Fix the root port on side zero. An edge flip toggles the descending leaves.
    masks = {0}
    for order in (left_order, right_order):
        pendant = [1 << i for i in order]
        prefixes = [sum(1 << i for i in order[:j]) for j in range(2, len(order) + 1)]
        cuts = pendant + prefixes
        masks.update(cuts)
        masks.update(a ^ b for a, b in combinations(cuts, 2))

    def tree_score(mask, order):
        # Minimum cut with fixed leaf colors. Each subtree keeps the possible
        # optimal root colors; disjoint possibilities cost one edge to combine.
        possible = 1 + ((mask >> order[0]) & 1)
        minimum = 0
        for leaf in (*order[1:], len(order)):
            color = 1 + ((mask >> leaf) & 1)
            if possible & color:
                possible &= color
            else:
                possible |= color
                minimum += 1
        return minimum

    maximum = [0] * 6
    for mask in masks:
        cost = tree_score(mask, left_order) + tree_score(mask, right_order)
        if cost < len(maximum):
            load = min(mask.bit_count(), len(left_order) + 1 - mask.bit_count())
            maximum[cost] = max(maximum[cost], load)
    return maximum


def local_tensors(order, side, leaf_totals=None, root_power=2):
    size = len(order)
    result = []
    for j, leaf in enumerate(order):
        right = size + side * size + j
        left = right - 1
        keys = ([left] if j else []) + ([right] if j + 1 < size else []) + [leaf]
        total = 2 if leaf_totals is None else leaf_totals[leaf]
        shape = (4,) * (len(keys) - 1) + (total + 1,)
        array = np.zeros(shape, dtype=np.float32)
        for indices in product(*(range(n) for n in shape)):
            leaf_power = indices[-1] if side == 0 else total - indices[-1]
            if j == 0:
                array[indices] = int(indices[0] == leaf_power)
            else:
                smaller = indices[0] + 1
                larger = indices[1] + 1 if j + 1 < size else root_power
                if larger >= leaf_power and smaller == larger - leaf_power + 1:
                    array[indices] = comb(larger, leaf_power) % 5
        result.append((array, keys))
    return result


def coefficient(left_order, right_order, path=None, leaf_totals=None, root_powers=(2, 2)):
    tensors = (local_tensors(left_order, 0, leaf_totals, root_powers[0])
               + local_tensors(right_order, 1, leaf_totals, root_powers[1]))
    for step in range(len(tensors) - 1):
        if path is None:
            # Small cross-checks only. Contract an adjacent pair of least combined rank.
            pairs = [(i, j) for i, j in combinations(range(len(tensors)), 2)
                     if set(tensors[i][1]) & set(tensors[j][1])]
            i, j = min(pairs, key=lambda pair: len(set(tensors[pair[0]][1]) | set(tensors[pair[1]][1])))
        else:
            i, j = path[step]
        a, a_keys = tensors[i]
        b, b_keys = tensors[j]
        shared = sorted(set(a_keys) & set(b_keys))
        assert shared
        a_axes = [a_keys.index(key) for key in shared]
        b_axes = [b_keys.index(key) for key in shared]
        # Products of residues 0..4 and every nonnegative partial sum are
        # exactly representable as binary32 integers before the new reduction.
        assert 16 * prod(a.shape[axis] for axis in a_axes) < 2**24
        joined = np.asarray(np.tensordot(a, b, axes=(a_axes, b_axes)))
        joined %= 5
        keys = [key for key in a_keys + b_keys if key not in shared]
        for index in sorted((i, j), reverse=True):
            tensors.pop(index)
        tensors.append((joined, keys))
    [(answer, keys)] = tensors
    assert not keys and answer.shape == ()
    return int(answer)


if __name__ == "__main__":
    from verify_two_tree_boundary_sums import direct_coefficient

    small = tuple(range(4))
    for order in permutations(small):
        size = len(small)
        first = [small[:j] for j in range(2, size)]
        second = [order[:j] for j in range(2, size)]
        assert coefficient(small, order) == direct_coefficient(size, first, second)
    left = tuple(range(32))
    right = tuple((7 * i + 7) % 32 for i in left)
    assert all(set(left[:j]) != set(right[:j]) for j in range(2, 32))
    assert graph_girth(left, right) == 11
    assert low_cut_profile(left, right) == [0, 0, 1, 2, 3, 4]
    assert coefficient(left, right, PATH) == 1
    print("The 33-port trees have no common internal split, physical girth 11, minority loads 1/2/3/4 at widths 2/3/4/5 and coefficient 1 mod 5")
