"""Check integral complementary link choices and the leaves of surviving cut trees."""
from itertools import product
from random import Random

from verify_two_partition_tests_for_ternary_networks import demand_count


def root_path_masks(parent):
    masks = [0]
    for vertex in range(1, len(parent)):
        masks.append(masks[parent[vertex]] | (1 << (vertex - 1)))
    return masks


def tripod(parent, masks, labels):
    a, b, c = labels
    pair_paths = (masks[a] ^ masks[b], masks[a] ^ masks[c], masks[b] ^ masks[c])
    arms = (pair_paths[0] & pair_paths[1], pair_paths[0] & pair_paths[2],
            pair_paths[1] & pair_paths[2])
    if 0 in arms:
        return arms[0] | arms[1] | arms[2], None
    median = masks.index(masks[a] ^ arms[0])
    upper = 1 << (median - 1) if median else 0
    fixed = next((arm for arm in arms if upper & arm), arms[0])
    optional = tuple(arm for arm in arms if arm != fixed)
    assert all(any(arm & ~mask == 0 for mask in masks) for arm in optional)
    return fixed, optional


def leaf_count(parent, missed):
    # Contract every tree edge except those of the missed cuts.
    root_of = [0]
    degrees = [0] * len(parent)
    for vertex in range(1, len(parent)):
        upper = root_of[parent[vertex]]
        if missed & (1 << (vertex - 1)):
            root_of.append(vertex)
            degrees[upper] += 1
            degrees[vertex] += 1
        else:
            root_of.append(upper)
    return degrees.count(1)


def minimum_root_paths(masks, selected):
    # Every lowest selected edge requires its own path. Higher selected
    # edges on the same branch can use that path.
    ends = [i for i in range(1, len(masks)) if selected & (1 << (i - 1))]
    return sum(not any(i != j and masks[i] & ~masks[j] == 0 for j in ends) for i in ends)


def test_tree(parent, banks):
    masks = root_path_masks(parent)
    fixed = 0
    switches = []
    for labels in banks:
        permanent, options = tripod(parent, masks, labels)
        fixed |= permanent
        if options:
            switches.append(options)
    bits = [1 << i for i in range(len(parent) - 1)]
    counts = [sum(bool(arm & bit) for pair in switches for arm in pair) for bit in bits]
    no_carrier = sum(bit for bit, c in zip(bits, counts) if not (bit & fixed) and c == 0)
    private = sum(bit for bit, c in zip(bits, counts) if not (bit & fixed) and c == 1)
    private_arms = sum(bool(arm & private) for pair in switches for arm in pair)
    allowance = minimum_root_paths(masks, no_carrier) + private_arms // 2
    for choices in product((0, 1), repeat=len(switches)):
        selected = [pair[side] for pair, side in zip(switches, choices)]
        loads = [sum(bool(arm & bit) for arm in selected) for bit in bits]
        if not all(c // 2 <= load <= (c + 1) // 2 for c, load in zip(counts, loads)):
            continue
        missing = [sum(bit for bit, load in zip(bits, v) if not (bit & fixed) and load == 0)
                   for v in (loads, [c - load for c, load in zip(counts, loads)])]
        assert all(miss & ~(no_carrier | private) == 0 for miss in missing)
        assert min(minimum_root_paths(masks, miss) for miss in missing) <= allowance
        assert min(leaf_count(parent, miss) for miss in missing) <= allowance + 1
        return len(switches), private_arms
    raise AssertionError('no complementary rounding')


def physical_replay(width):
    # Each side of the only minimum cut has internally wider wiring.
    left = [(0, 1), (1, 2), (2, 0)] * (width // 2 + 1)
    right = [(u + 3, v + 3) for u, v in left]
    wires = left + right + [(0, 3)] * width
    regions = [(0, 1, 3), (2, 4, 5)]
    part = {0, 1, 2}
    assert all(part.intersection(bank) and set(bank) - part for bank in regions)
    virtual = [(0, 3), (2, 4)]
    cuts = [{v for v in range(5) if mask & (1 << v)} for mask in range(1, 32)]
    def size(edges, shore):
        return sum((u in shore) != (v in shore) for u, v in edges)
    assert [cut for cut in cuts if size(wires, cut) <= width] == [part]
    assert min(size(wires + virtual, cut) for cut in cuts) >= width + 1
    internal = [(bank[i], bank[(i + 1) % 3]) for bank in regions for i in range(3)]
    return demand_count(6, wires + internal)


if __name__ == '__main__':
    rng = Random(37510)
    cases = []
    for trial in range(1600):
        n = rng.randint(4, 18)
        parent = [0] + [rng.randrange(i) for i in range(1, n)]
        banks = [tuple(rng.randrange(n) for _ in range(3)) for _ in range(rng.randint(1, 12))]
        cases.append(test_tree(parent, banks))
    print('Tripod systems, branching tripods, private optional arms:',
          len(cases), sum(k for k, _ in cases), sum(h for _, h in cases))
    totals = [physical_replay(w) for w in (3, 5)]
    assert totals[1] == 3**5
    print('Native balanced demands attained at widths three and five:', totals)
