"""Check the centroid-layer formulas directly on small spanning forests."""

from collections import Counter
from functools import cache
from math import prod

from verify_centroid import forest_polynomial, multiply, quotient, truncate
from verify_centroid_edge import edges_at_root, require, rooted_shapes


@cache
def order(tree):
    return 1 + sum(map(order, tree))


@cache
def rooted(tree):
    return forest_polynomial(range(order(tree)), edges_at_root(tree), 0)


def diff(poly, index):
    result = Counter()
    for part, mult in poly.items():
        if index in part:
            i = part.index(index)
            result[part[:i] + part[i + 1:]] += mult * part.count(index)
    return result


def evaluate(poly, x):
    return sum(mult * prod(x[i] for i in part) for part, mult in poly.items())


def connected(n, edges):
    """Count connected induced sets by (size, boundary), also at vertex zero."""
    full, marked = Counter(), Counter()
    for mask in range(1, 1 << n):
        size = mask.bit_count()
        inside = boundary = 0
        for a, b in edges:
            left, right = mask >> a & 1, mask >> b & 1
            inside += left * right
            boundary += left ^ right
        if inside == size - 1:
            full[size, boundary] += 1
            if mask & 1:
                marked[size, boundary] += 1
    return full, marked


def check_layers(tree, whole, b, m):
    n = order(tree)
    full, marked = connected(n, edges_at_root(tree))
    high = {part: mult for part, mult in full.items() if sum(part) > b + 1}
    high_marked = {part: mult for part, mult in marked.items() if sum(part) > b + 1}
    require(high == high_marked, "A large set with its boundary missed the centroid")
    if len(tree) >= b:
        require(min(map(sum, marked)) >= b + 1, "Wrong lower degree at the centroid")
    derivatives = {i: diff(whole, i) for i in range(1, n + 1)}
    p = rooted(tree)
    for z in range(2, n + 3):
        t = 1 - z
        x = [0] + [z * t ** (i - 1) for i in range(1, n + 1)]
        for i, poly in derivatives.items():
            count = sum(mult * z ** d for (k, d), mult in full.items() if k == i)
            require(evaluate(poly, x) == count, "Connected-set derivative mismatch")
        require(sum(mult * t ** k * z ** d for (k, d), mult in marked.items()) == t,
                "Rooted specialization mismatch")
        for w in range(1, m + 3):
            x[b] = z * t ** (b - 1) + w
            layer = sum(mult * prod(x[i] for i in part) for part, mult in p.items()
                        if sum(part) == n - b)
            require(evaluate(whole, x) == z * (1 + w) ** m + w * layer,
                    "Perturbed layer mismatch")


def check_edge(tree, whole, b):
    n = order(tree)
    h = n - b
    i = next(i for i, branch in enumerate(tree) if order(branch) == b)
    small, large = tree[i], tree[:i] + tree[i + 1:]
    c = max(map(order, small + large))
    require(max(k[0] for k in whole if len(k) == 2 and k[0] != b) == c,
            "Second edge size mismatch")
    dh, db = diff(whole, h), diff(whole, b)
    diagonal = diff(db, b)
    require(all(v % 2 == 0 for v in diagonal.values()), "Odd diagonal derivative")
    section = {part: v // 2 for part, v in diagonal.items()}
    recovered = Counter()
    for j in range(c + 1, h + 1):
        terms = diff(db, j)
        if j <= b:
            terms.subtract(multiply(section, diff(dh, j), h - j))
        require(all(value >= 0 for value in terms.values()), "Negative second derivative")
        recovered.update(+terms)
    require(recovered == truncate(rooted(large), h - c - 1), "Wrong large side")
    cap = min(h - c - 1, b - 2)
    numerator = {part[:-1]: mult for part, mult in whole.items() if part[-1] > b}
    require(quotient(numerator, recovered, cap) == truncate(rooted(small), cap),
            "Wrong small side")
    return cap == b - 2


def main():
    counts = Counter()
    witness = []
    for n, trees in rooted_shapes(11).items():
        if n < 3:
            continue
        for tree in trees:
            b = max(map(order, tree))
            m = sum(order(branch) == b for branch in tree)
            if 2 * b > n:
                continue
            whole = forest_polynomial(range(n), edges_at_root(tree))
            counts["orientations"] += 1
            counts["forests"] += 2 ** (n - 1)
            counts["degree"] += len(tree) >= b
            check_layers(tree, whole, b, m)
            if 2 * b == n:
                continue
            counts["many"] += m >= b - 1
            if m == 1:
                counts["unique"] += 1
                counts["gap"] += check_edge(tree, whole, b)
            if n == 7 and tree in (((), (), (), (((),),)), ((), ((),), ((), ()))):
                witness.append(whole)
    require(len(witness) == 2, "Lost the seven-vertex pair")
    high = [{part: mult for part, mult in u.items() if part[-1] > 3} for u in witness]
    require(high[0] == high[1], "Different high layers")
    require(sorted(u[(2, 2, 3)] for u in witness) == [0, 1], "Missing separator")
    mixed = tuple(rooted_shapes(4)[4][:3])
    check_layers(mixed, forest_polynomial(range(13), edges_at_root(mixed)), 4, 3)
    print(dict(counts))
    print("Three distinct order-four branches at the multiplicity threshold passed.")
    print("Centroid layers, diagonal derivative and seven-vertex separator passed.")


if __name__ == "__main__":
    main()
