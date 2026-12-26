"""Decide bounded-carving-width five-flow existence by saturating boundary states."""

import argparse
from collections import defaultdict, deque
from functools import lru_cache
from itertools import product


@lru_cache(None)
def conserved_words(modulus, arity):
    return tuple(word for word in product(range(1, modulus), repeat=arity)
                 if sum(word) % modulus == 0)


def set_indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


@lru_cache(None)
def relabel_maps(modulus, arity):
    words = conserved_words(modulus, arity)
    positions = {word: i for i, word in enumerate(words)}
    order = tuple(range(arity))
    # A cycle and an adjacent interchange generate every port permutation.
    generators = (order[1:] + order[:1], (1, 0) + order[2:]) if arity >= 2 else ()
    return tuple(tuple(positions[tuple(word[i] for i in permutation)] for word in words)
                 for permutation in generators)


@lru_cache(maxsize=16384)
def relabel_masks(modulus, arity, mask):
    return tuple(sum(1 << permutation[i] for i in set_indices(mask))
                 for permutation in relabel_maps(modulus, arity))


@lru_cache(None)
def compatible_rows(modulus, left_arity, right_arity, pairs):
    left = conserved_words(modulus, left_arity)
    right = conserved_words(modulus, right_arity)
    parent = conserved_words(modulus, left_arity + right_arity - 2 * pairs)
    parent_bits = {word: 1 << i for i, word in enumerate(parent)}
    matching = defaultdict(list)
    for i, word in enumerate(right):
        matching[word[:pairs]].append((i, word[pairs:]))
    rows = []
    for word in left:
        first_paired = left_arity - pairs
        opposite = tuple(-value % modulus for value in word[first_paired:])
        prefix = word[:first_paired]
        rows.append(tuple((i, parent_bits[prefix + suffix])
                          for i, suffix in matching[opposite]))
    return tuple(rows)


@lru_cache(maxsize=65536)
def join_masks(modulus, left_arity, left_mask, right_arity, right_mask, pairs):
    rows = compatible_rows(modulus, left_arity, right_arity, pairs)
    result = 0
    for i in set_indices(left_mask):
        for j, parent_bit in rows[i]:
            if right_mask & (1 << j):
                result |= parent_bit
    return result


def saturate(width):
    # The value for each exact five-support is the set of witnessed six-words.
    states = {}
    pending = deque()
    queued = set()

    def record(arity, five, six):
        key = (arity, five)
        previous = states.get(key, 0)
        if six & ~previous:
            states[key] = previous | six
            if key not in queued:
                pending.append(key)
                queued.add(key)

    for arity in range(width + 1):
        record(arity, (1 << len(conserved_words(5, arity))) - 1,
               (1 << len(conserved_words(6, arity))) - 1)

    while pending:
        key = pending.popleft()
        queued.remove(key)
        arity, five = key
        six = states[key]
        if not arity:
            if not five:
                break
            # A closed flowable component changes no remaining boundary support.
            continue
        for new_five, new_six in zip(relabel_masks(5, arity, five),
                                     relabel_masks(6, arity, six)):
            record(arity, new_five, new_six)
        for (other_arity, other_five), other_six in tuple(states.items()):
            if not other_arity:
                continue
            for pairs in range(min(arity, other_arity) + 1):
                parent_arity = arity + other_arity - 2 * pairs
                if parent_arity > width or parent_arity == 1:
                    continue
                children = ((arity, five, six), (other_arity, other_five, other_six))
                for left, right in (children, children[::-1]):
                    la, lf, ls = left
                    ra, rf, rs = right
                    joined_six = join_masks(6, la, ls, ra, rs, pairs)
                    if joined_six:
                        joined_five = join_masks(5, la, lf, ra, rf, pairs)
                        record(parent_arity, joined_five, joined_six)
    return states


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=5)
    args = parser.parse_args()
    if args.width < 0:
        parser.error("width must be nonnegative")
    states = saturate(args.width)
    counts = []
    for arity in range(args.width + 1):
        witnesses = [six for (j, _), six in states.items() if j == arity]
        counts.append((len(witnesses), sum(mask.bit_count() for mask in witnesses)))
    if args.width == 5:
        assert counts == [(1, 1), (0, 0), (1, 5), (1, 20), (7, 420), (48, 16760)]
        assert (0, 0) not in states
    print("Arity, distinct five-supports, witnessed states")
    for arity, (supports, witnessed) in enumerate(counts):
        print(arity, supports, witnessed)
    print("Closed nonflowable state:", (0, 0) in states)


if __name__ == "__main__":
    main()
