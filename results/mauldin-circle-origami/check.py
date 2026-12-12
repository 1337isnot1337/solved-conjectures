"""Exhaust small versions of the simultaneous-freezing construction.

Use short blocks for enumeration. The estimates for gauge size and large
covering numbers as the scales diverge are in the written proof.
"""
from itertools import product


def test_stage(k):
    q = k.bit_length()  # ceil(log2(k + 1))
    words = {format(i, f"0{q}b") for i in range(2**q)}
    forced = []
    for j in range(k + 1):
        words = {x + bit for x in words for bit in "01"}
        start = len(next(iter(words)))
        forced.append(start)
        words = {x + y for x in words for y in ("00", "01", "10", "11")
                 if y == "00" or int(x[:q], 2) == j}
        if {x[:q] for x in words} != {format(i, f"0{q}b") for i in range(2**q)}:
            raise AssertionError("lost a label")
    # Independently find which blocks are all zero in the final words.
    masks = set()
    for x in words:
        masks.add(sum(1 << j for j, p in enumerate(forced) if x[p:p+2] == "00"))
    count = 0
    for ms in product(masks, repeat=k):
        shared = (1 << (k + 1)) - 1
        for mask in ms:
            shared &= mask
        if not shared:
            raise AssertionError((k, ms))
        count += 1
    return len(words), count


for k in range(1, 7):
    words, tuples = test_stage(k)
    print(f"k={k}: {words} surviving words, {tuples} tuples of zero-block masks checked")
