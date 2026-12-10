"""Exact subset order and flippable-pair counts."""

from collections import defaultdict
from itertools import pairwise


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def subset_order(weights):
    if any(w <= 0 for w in weights):
        raise ValueError("weights must be positive")
    sums = [(0, 0)]
    for i, w in enumerate(weights):
        sums.extend((value + w, mask | (1 << i)) for value, mask in sums[:])
    sums.sort()
    if any(a[0] == b[0] for a, b in pairwise(sums)):
        raise ValueError("subset sums must be distinct")
    return sums


def flippable_count(weights):
    """Count disjoint pairs whose every common translate is adjacent."""
    seen = defaultdict(int)
    for (_, a), (_, b) in pairwise(subset_order(weights)):
        seen[a & ~b, b & ~a] += 1
    return sum(hits == 1 << (len(weights) - (a | b).bit_count())
               for (a, b), hits in seen.items())


def submasks(mask):
    value = mask
    while True:
        yield value
        if value == 0:
            return
        value = (value - 1) & mask
