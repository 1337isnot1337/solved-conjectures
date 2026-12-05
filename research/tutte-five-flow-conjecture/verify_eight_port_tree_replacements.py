"""Check every labelled smaller forest on the ports of each six-site cubic tree."""

from functools import lru_cache
from itertools import product

from verify_connected_seven_port import partitions


@lru_cache(maxsize=None)
def rooted(mask):
    """Internal descendant sets in rooted binary trees on the given leaf set."""
    if mask.bit_count() == 1:
        return ((),)
    result = []
    least = mask & -mask
    left = (mask-1) & mask
    while left:
        if left & least:
            right = mask ^ left
            for ltree in rooted(left):
                for rtree in rooted(right):
                    result.append((mask,) + ltree + rtree)
        left = (left-1) & mask
    return tuple(result)


def component_cutsets(block):
    # Root an unrooted trivalent tree at its least terminal. Its neighbor's
    # entire descendant set displays the root terminal edge and is omitted.
    if block.bit_count() == 2:
        return ((),)
    return tuple(t[1:] for t in rooted(block ^ (block & -block)))


def old_splits(edges):
    adj = [[] for _ in range(6)]
    for i, j in edges:
        adj[i].append(j)
        adj[j].append(i)
    port_masks = []
    cursor = 0
    for nbr in adj:
        n = 3-len(nbr)
        port_masks.append(((1 << n)-1) << cursor)
        cursor += n
    assert cursor == 8

    def leaves(i, parent):
        return port_masks[i] | sum(leaves(j, i) for j in adj[i] if j != parent)

    return [leaves(i, j) for i, j in edges]


def main():
    words = [(1, *w) for w in product(range(1, 5), repeat=7) if (1+sum(w)) % 5 == 0]
    all_bits = (1 << len(words))-1
    zeros = {}
    for mask in range(1, 256):
        pos = [i for i in range(8) if mask >> i & 1]
        zeros[mask] = sum(1 << j for j, w in enumerate(words) if sum(w[i] for i in pos) % 5 == 0)
    shapes = (
        ((0, 1), (1, 2), (2, 3), (3, 4), (4, 5)),
        ((0, 1), (1, 2), (2, 3), (0, 4), (0, 5)),
        ((0, 1), (1, 2), (0, 3), (3, 4), (0, 5)),
        ((0, 1), (0, 2), (0, 3), (1, 4), (1, 5)),
    )
    bad = []
    for shape in shapes:
        signature = 0
        for m in old_splits(shape):
            signature |= zeros[m]
        assert (all_bits ^ signature).bit_count() == 729
        bad.append(signature)
    counts = {2: 0, 3: 0, 4: 0}
    minimum = len(words)
    for part in partitions(8):
        if len(part) < 2:
            continue
        blocks = [sum(1 << i for i in b) for b in part]
        balanced = all_bits
        for b in blocks:
            balanced &= zeros[b]
        for choices in product(*(component_cutsets(b) for b in blocks)):
            live = balanced
            for internal in choices:
                for m in internal:
                    live &= ~zeros[m]
            for blocked in bad:
                hits = (live & blocked).bit_count()
                assert hits
                minimum = min(minimum, hits)
            counts[len(part)] += 1
    assert counts == {2: 4095, 3: 910, 4: 105}
    print(f'{sum(counts.values())} labelled forests on each of four shapes; '
          f'minimum common projective words {minimum}')


if __name__ == '__main__':
    main()
