"""Exact checks for two marked vertices and sums of contractions on cacti."""

from itertools import combinations, product
from math import prod
from random import Random


def multiply(a, b):
    out = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def all_weights(u, v):
    """Check the log-concavity quadratics of u + lambda*t*v on [0, infinity)."""
    w = [0] + v + [0]
    if len(u) != len(w) or min(u) <= 0 or min(v) <= 0:
        raise AssertionError((u, v))
    for i in range(1, len(u)-1):
        a = u[i]**2 - u[i-1]*u[i+1]
        b = 2*u[i]*w[i] - u[i-1]*w[i+1] - u[i+1]*w[i-1]
        c = w[i]**2 - w[i-1]*w[i+1]
        if min(a, c) < 0 or (b < 0 and b*b > 4*a*c):
            raise AssertionError((u, v, i, a, b, c))
    return len(u)-2


def rooted_trees(n, edges, pair=None):
    """Contract first, then enumerate the possible underlying undirected trees."""
    root = 0
    labels = list(range(n))
    if pair is not None:
        u, v = pair
        labels[v] = u
        root = labels[root]
    rank = len(set(labels))-1
    out = [0]*(rank+1)
    arcs = [(labels[a], labels[b]) for a, b in edges if labels[a] != labels[b]]
    for tree in combinations(arcs, rank):
        reached = {root}
        pending = [root]
        forward = 0
        for v in pending:
            for a, b in tree:
                if v == a or v == b:
                    u = b if v == a else a
                    if u not in reached:
                        pending.append(u)
                        reached.add(u)
                        forward += int(u == a)
        if len(reached) == rank+1:
            out[forward] += 1
    return out


def cactus(lengths, rng):
    edges = []
    n = 1
    for length in lengths:
        walk = [rng.randrange(n)] + list(range(n, n+length-1))
        edges.extend(zip(walk, walk[1:]+walk[:1]))
        n += length-1
    tree = rooted_trees(n, edges)
    if sum(tree) != prod(lengths):
        raise AssertionError((lengths, tree))
    pairs = list(combinations(range(n), 2))
    rng.shuffle(pairs)
    result = [0]*(n-1)
    for pair in pairs[:6]:
        factor = rng.randrange(1, 9)
        d = rooted_trees(n, edges, pair)
        result = [a+factor*b for a, b in zip(result, d)]
    return tree, result


def main():
    count = comparisons = 0
    for a, b, c, d in product(range(1, 10), repeat=4):
        u = multiply([1]*(a+b), [1]*(c+d))
        v = multiply(multiply([1]*a, [1]*b), multiply([1]*c, [1]*d))
        count += 1
        comparisons += all_weights(u, v)
        w = [0] + v + [0]
        for i in range(1, len(u)-1):
            if 2*u[i]*w[i] < u[i-1]*w[i+1]+u[i+1]*w[i-1]:
                raise AssertionError((a, b, c, d, i))
    print(count, "gap tuples,", comparisons, "synchronization comparisons")

    rng = Random(5252)
    samples = [cactus(lengths, rng)
               for size in (1, 2, 3) for lengths in product((2, 3, 4, 5), repeat=size)]
    count = comparisons = 0
    for (a, c), (b, d) in product(samples, repeat=2):
        count += 1
        comparisons += all_weights(multiply(a, b), multiply(c, d))
    print(count, "pairs of weighted examples,", comparisons, "quadratic comparisons")


if __name__ == "__main__":
    main()
