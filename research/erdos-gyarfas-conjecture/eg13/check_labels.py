"""Check the local five-position argument of TIGHT-SIDE.md with binary masks."""

from itertools import combinations, product


def masks(size, weights):
    return [v for v in range(1 << size) if v.bit_count() in weights]


def covers(first, second, inputs):
    return all(2 in ((first ^ v).bit_count(), (second ^ v).bit_count()) for v in inputs)


def main():
    # Allocate five distinguished coordinates. Coverage by an odd mask uses at
    # most five positions and depends on the number of outside positions only.
    odd = masks(5, (1, 3))
    choices = [v | ((1 << extra) - 1) << 5 for v in range(32) for extra in range(6)
               if v.bit_count() + extra in (1, 3, 5)]
    assert not any(all((a ^ v).bit_count() == 2 for v in odd) for a in choices)
    odd_covers = [(a, b) for a, b in combinations(choices, 2) if covers(a, b, odd)]
    assert odd_covers == [(32, 31)]

    # An even mask of weight >4 covers nothing. The other block cannot
    # cover zero and all pairs on its own. A zero-sum triple of masks of
    # weight <=4 uses at most six different outside positions in each block.
    even = masks(5, (0, 2))
    choices = masks(11, (0, 2, 4))
    assert not any(all((a ^ v).bit_count() == 2 for v in even) for a in choices)
    labels = {(a, b) for a, b in product(choices, repeat=2) if covers(a, b, even)}
    first = {(a, 0) for a in masks(11, (2,))}
    marked = {((1 << i) | (1 << j), 31 ^ (1 << i))
              for i in range(5) for j in range(5, 11)}
    assert labels == first | marked | {(b, a) for a, b in first | marked}
    triples = 0
    for a, b in product(labels, repeat=2):
        c = (a[0] ^ b[0], a[1] ^ b[1])
        if c in labels:
            assert sum(v in marked for v in (a, b, c)) % 2 == 0
            triples += 1
    print(f"{len(odd_covers)} odd cover up to block order and outside names")
    print(f"{len(labels)} even labels, {triples} ordered zero-sum triples on 5+6 positions")


if __name__ == "__main__":
    main()
