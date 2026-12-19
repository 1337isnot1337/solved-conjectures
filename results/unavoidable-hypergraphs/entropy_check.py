"""Check extension counts against entropy ratios on small exact type classes."""

from collections import Counter, defaultdict
from itertools import product
from math import prod


def histogram_power(words):
    return prod(c**c for c in Counter(words).values())


def check(r, length):
    V = range(r)
    types = defaultdict(list)
    for seq in product(range(1 << r), repeat=length):
        edge = tuple(tuple(x >> i & 1 for x in seq) for i in V)
        types[tuple(sorted(seq))].append(edge)

    count = 0
    for seq, edges in types.items():
        for y in V:
            rest = [i for i in V if i != y]
            for mask in range(1 << len(rest)):
                S = [i for j, i in enumerate(rest) if mask >> j & 1]
                extensions = defaultdict(set)
                for edge in edges:
                    extensions[tuple(edge[i] for i in S)].add(edge[y])
                # exp(length * H(y|S)) is exactly a ratio of integer products.
                def weight(A):
                    return histogram_power(tuple(x >> i & 1 for i in A) for x in seq)
                top, bottom = weight(S), weight(S+[y])
                assert all(len(values)*bottom <= top for values in extensions.values())
                count += 1
    return len(types), count


if __name__ == "__main__":
    for r, length in ((3, 4), (4, 3)):
        print(r, length, check(r, length))
