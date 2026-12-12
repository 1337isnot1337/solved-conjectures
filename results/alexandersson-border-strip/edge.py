"""Small exact tests for the identities in EDGE.md."""

from collections import Counter
from functools import cache
from itertools import product
from math import comb

from check import partitions, require, strips
from tall import removals


@cache
def lower(shape, c, parts, signed):
    """Fill the skew diagram left after an initial column of c cells."""
    if not parts:
        return int(shape == (1,) * c)
    count = 0
    for k, rest in removals(shape):
        if k == parts[-1]:
            padded = rest + (0,) * (len(shape) - len(rest))
            height = sum(a != b for a, b in zip(shape, padded)) - 1
            sign = (-1)**height if signed else 1
            count += sign * lower(rest, c, parts[:-1], signed)
    return count


@cache
def marked(tail, pi, t, signed):
    size = sum(tail)
    subsets = Counter({(): 1})
    for part in pi:
        subsets += Counter({q + (part,): m for q, m in subsets.items()
                            if sum(q) + part <= size})
    count = 0
    for q, m in subsets.items():
        for c in range(size - sum(q) + 1):
            k = size - sum(q) - c
            sign = (-1)**c if signed else 1
            count += m * sign * comb(t, k) * lower(tail, c, q + (1,)*k, signed)
    return count


@cache
def main_term(n, d, r):
    if min(d, r) < 0:
        return 0
    if d + r == 0:
        counts = [1] + [0]*n
        for k in range(1, n+1, 2):
            for j in range(n, k-1, -1):
                counts[j] += counts[j-k]
        return counts[n]
    return sum(main_term(m, d-1, r) + main_term(m, d, r-1)
               + main_term(m, d-1, r-1) for m in range(n))


def check():
    totals = Counter()
    for n in range(2, 18):
        weights = list(partitions(n, n))
        for mu in weights:
            t = mu.count(1)
            pi = mu[:len(mu)-t]
            for d in range(min(n//2, 4)+1):
                for tail in partitions(d, d):
                    shape = (n-d,) + tail
                    require(marked(tail, pi, t, True) == strips(shape, mu, True),
                            ("character", shape, mu))
                    totals["character"] += 1
                    # The first strip already extends beyond the lower diagram.
                    if pi and pi[0] > 2*d:
                        require(marked(tail, pi, t, False) == strips(shape, mu, False),
                                ("separated", shape, mu))
                        totals["separated"] += 1
        for d, r in product(range(5), repeat=2):
            direct = sum((-1)**(n-len(mu)) * comb(mu.count(1), d)
                         * comb(mu.count(1), r) for mu in weights)
            require(direct == main_term(n, d, r), ("recurrence", n, d, r))
            totals["recurrence"] += 1
        strips.cache_clear()
    print(dict(totals))


if __name__ == "__main__":
    check()
