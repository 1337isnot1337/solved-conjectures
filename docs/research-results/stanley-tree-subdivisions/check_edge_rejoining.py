"""Finite checks of the one-edge rejoining obstruction using integer polynomials."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import permutations, combinations_with_replacement
from math import gcd

from check_centroid_layers import connected, order
from verify_centroid import forest_polynomial
from verify_centroid_edge import edges_at_root, require, rooted_shapes


def mul(a, b):
    terms = Counter()
    for (i, j), m in a.items():
        for (k, l), n in b.items():
            terms[i + k, j + l] += m * n
    return terms


@cache
def rooted_sets(tree):
    p = Counter({(1, 0): 1})
    for child in tree:
        p = mul(p, rooted_sets(child) + Counter({(0, 1): 1}))
    return p


@cache
def shifted(tree):
    p = rooted_sets(tree).copy()
    p[0, 1] = 1
    p[0, 0] = -1
    return p


def join(a, b):
    return tuple(sorted(a + (b,), key=lambda t: (order(t), t)))


@cache
def unmarked(tree):
    edges = edges_at_root(tree)
    adj = [[] for _ in range(order(tree))]
    for i, j in edges:
        adj[i].append(j)
        adj[j].append(i)

    def at(v, parent):
        return "(" + "".join(sorted(at(w, v) for w in adj[v] if w != parent)) + ")"

    return min(at(v, -1) for v in range(len(adj)))


@cache
def value(tree):
    return sum(n * 2**i * 3**j for (i, j), n in shifted(tree).items())


def check_join(a, b):
    def counts(t):
        return connected(order(t), edges_at_root(t))[0]

    result = counts(a) + counts(b)
    result.update(mul(shifted(a), shifted(b)))
    result.subtract({(0, 0): 1, (0, 1): -2, (0, 2): 1})
    require(result == counts(join(a, b)), "Wrong connected-set joining formula")


def tiles(t, p):
    return int(order(t) % p == 0) + sum(tiles(child, p) for child in t)


def check():
    classes = defaultdict(list)
    formulas = 0
    for n, trees in rooted_shapes(8).items():
        for tree in trees:
            classes[unmarked(tree)].append(tree)
            if n <= 7:
                check_join(tree, ((), ()))
                formulas += 1
    # Add one larger example so the order-three quotient is seen on three blocks.
    leaf = ()
    classes["three blocks"] = [chain(3, leaf, back) for back in (False, True)]
    classes["two larger blocks"] = [chain(2, ((leaf,),), back) for back in (False, True)]
    ratios = defaultdict(list)
    for group in classes.values():
        for a, b in permutations(group, 2):
            require(unmarked(a) == unmarked(b), "Not a pair of rootings")
            require(shifted(a) != shifted(b), "Rooted completeness failed")
            ratios[Fraction(value(a), value(b))].append((a, b))
    matches = Counter()
    witness = None
    for bucket in ratios.values():
        for (a, b), (c, d) in combinations_with_replacement(bucket, 2):
            if (a, b) == (c, d) or mul(shifted(a), shifted(d)) != mul(shifted(b), shifted(c)):
                continue
            g = gcd(order(a), order(c))
            require(g > 2, "A reduced fraction was too short")
            matches[g] += 1
            if g in (3, 5, 7):
                for t in (a, b, c, d):
                    require(g * tiles(t, g) == order(t), "Missing prime partition")
            if g == 8 and unmarked(join(a, d)) != unmarked(join(b, c)):
                witness = join(a, d), join(b, c)
            if g == 3:
                require(unmarked(join(a, d)) == unmarked(join(b, c)), "Wrong rejoining")
    require(matches[3] and matches[5], "Missing nonconstant quotient tests")
    require(witness is not None, "Missing limitation at order sixteen")
    examples = [forest_polynomial(range(16), edges_at_root(tree)) for tree in witness]
    require(sorted(u[(2, 7, 7)] for u in examples) == [1, 2], "Missing separating partition")
    print(f"{formulas} direct connected-set checks, "
          f"{sum(map(len, ratios.values()))} ordered root changes")
    print("Exact equal-ratio pairs by gcd, excluding the same ordered pair:", dict(matches))


def chain(n, tail, backwards):
    # Each block has an oriented edge and an extra rooted branch at its second vertex.
    extra = (tail,)
    if n == 1:
        return join(extra, ()) if backwards else (extra,)
    rest = chain(n - 1, tail, backwards)
    return join(extra, (rest,)) if backwards else (join(extra, rest),)


if __name__ == "__main__":
    check()
