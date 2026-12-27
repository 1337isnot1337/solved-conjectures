"""Exact finite checks for the second split theorem. Python 3.10+, no packages."""

from collections import Counter
from functools import cache
from itertools import product
from math import comb


def require(ok, context):
    if not ok:
        raise AssertionError(context)


@cache
def order(tree):
    return 1 + sum(map(order, tree))


@cache
def leaves(tree):
    return sum(map(leaves, tree)) if tree else 1


def rooted_trees(limit):
    """Unordered lists of smaller trees, sorted by order and generation index."""
    smaller = []

    def forests(n, start=0):
        if n == 0:
            yield ()
            return
        for i in range(start, len(smaller)):
            child = smaller[i]
            if order(child) > n:
                break
            for rest in forests(n - order(child), i):
                yield (child,) + rest

    result = {0: []}
    for n in range(1, limit + 1):
        result[n] = list(forests(n - 1))
        smaller.extend(result[n])
    return result


def parents(tree):
    result = []

    def visit(t, parent):
        index = len(result)
        result.append(parent)
        for child in t:
            visit(child, index)

    visit(tree, -1)
    return result


def enumerate_forests(tree):
    """Compute U and P directly from subsets of edges, rooting at node zero."""
    par = parents(tree)
    n = len(par)
    full, omitted = Counter(), Counter()
    for edges in range(1 << (n - 1)):
        size = [1] * n
        parts = []
        for v in range(n - 1, 0, -1):
            if edges & (1 << (v - 1)):
                size[par[v]] += size[v]
            else:
                parts.append(size[v])
        omitted[tuple(sorted(parts))] += 1
        parts.append(size[0])
        full[tuple(sorted(parts))] += 1
    return full, omitted


def connected(tree, mask):
    """Count connected sets and those meeting mask by direct vertex subsets."""
    par = parents(tree)
    n = len(par)
    neighbors = [0] * n
    for v in range(1, n):
        neighbors[par[v]] |= 1 << v
        neighbors[v] |= 1 << par[v]
    all_sets, hit = Counter(), Counter()
    for group in range(1, 1 << n):
        reached = frontier = group & -group
        near = 0
        while frontier:
            bit = frontier & -frontier
            frontier -= bit
            near |= neighbors[bit.bit_length() - 1]
            new = near & group & ~reached
            reached |= new
            frontier |= new
        if reached == group:
            key = group.bit_count(), (near & ~group).bit_count()
            all_sets[key] += 1
            if group & mask:
                hit[key] += 1
    return all_sets, hit


@cache
def rooted_sets(tree):
    return connected(tree, 1)[1]


def derivative(poly, r):
    out = Counter()
    for parts, count in poly.items():
        if r in parts:
            i = parts.index(r)
            out[parts[:i] + parts[i + 1:]] += count * parts.count(r)
    return out


def connected_from_u(full, n):
    out = Counter()
    for parts, count in full.items():
        k = len(parts) - 1
        for i in parts:
            d = n - i - k
            for j in range(d + 1):
                out[i, k + j] += count * comb(d, j) * (-1) ** j
    require(all(v >= 0 for v in out.values()), "connected derivative")
    return +out


def series_product(left, right, cutoff):
    return [sum(left[i] * right[k - i] for i in range(k + 1))
            for k in range(cutoff + 1)]


def specialize(poly, cutoff):
    coeffs = [0] * (cutoff + 1)
    for parts, count in poly.items():
        k = sum(parts)
        if k <= cutoff:
            coeffs[k] += count * (-1) ** (k - len(parts))
    return coeffs


def recover_leaves(f, full, m, big, c):
    """Recover the distribution in (1) from the observable polynomials alone."""
    cutoff = c - 2
    numerator = specialize(derivative(f, c), cutoff)
    denominator = specialize(f, cutoff)
    require(denominator[0] == 1, "constant term")
    log_derivative = []
    for k in range(cutoff + 1):
        log_derivative.append(numerator[k] - sum(
            log_derivative[i] * denominator[k - i] for i in range(k)))
    if m - c <= cutoff:
        # D_{m,M-1} gives the B leaf count. Divide by two if the marks coincide.
        b = derivative(derivative(full, m), big - 1)[(1,)]
        if m == big - 1:
            require(b % 2 == 0, "tied marks")
            b //= 2
        ell = f[(1,)] - b
        d = m - c
        for j in range(cutoff - d + 1):
            value = comb(ell, d) * (-1) ** j * comb(ell + j - 1, j)
            log_derivative[d + j] -= value
    powers = series_product(log_derivative,
                            [comb(c - 1, j) for j in range(cutoff + 1)], cutoff)
    counts = Counter()
    for k in range(cutoff + 1):
        # Substitute t = w-1. The coefficient of w^k has leaf count c-1-k.
        counts[c - 1 - k] = sum(powers[j] * comb(j, k) * (-1) ** (j - k)
                                  for j in range(k, cutoff + 1))
    return counts


def check_pair(a, b, c, stats):
    m, big = order(a), order(b)
    n = m + big
    tree = b + (a,)
    full, omitted = enumerate_forests(tree)
    stats["pairs"] += 1
    stats["forests"] += 1 << (n - 1)
    splits = sorted(i for (i, *tail), count in full.items() if len(tail) == 1
                    for _ in range(count))
    require(splits[-2:] == [c, m], "split list")
    observed = Counter({parts[:-1]: count for parts, count in full.items()
                        if parts[-1] > m})
    require(observed == {p: v for p, v in omitted.items() if sum(p) < big},
            "centroid prefix")

    all_sets, hit = connected(tree, 1 | (1 << big))
    require(connected_from_u(full, n) == all_sets, "C from U")
    lhs = Counter()
    for side in (a, b):
        for (i, j), value in rooted_sets(side).items():
            lhs[i, j + 1] += value
    for ((i, j), x), ((k, l), y) in product(rooted_sets(a).items(),
                                               rooted_sets(b).items()):
        lhs[i + k, j + l] += x * y
    require(lhs == hit, "endpoint union")
    require(all(i + j <= c + 1 for i, j in all_sets - hit), "avoiding both")
    if c >= 2 and big >= 2 * c - 1 and len(a) >= 2:
        counts = recover_leaves(observed, full, m, big, c)
        actual = Counter(leaves(d) for d in a + b if order(d) == c)
        require(counts == actual, ("leaf distribution", a, b, counts, actual))
        outside = sum(v for (i, j), v in all_sets.items() if i == 1 and j >= c)
        require(outside - counts[c - 1] == (len(a) + 1 >= c) + (len(b) + 1 >= c),
                "subtract stars")
        stats["leaf tests"] += 1
        if m - c <= c - 2:
            stats["correction tests"] += 1
    if min(len(a), len(b)) + 1 < c:
        return
    stats["degree condition"] += 1
    if m == big:
        stats["balanced"] += 1
    if m == c + 1 and big == 2 * c - 1 and c >= 3:
        stats["short case"] += 1
    require(all(i + j >= c + 1 for i, j in hit), "meeting endpoints")
    # Lift 1-z^2 to total degree c+1. Match higher layers on y+z=1
    # at n+1 points, which checks the polynomial identity by interpolation.
    for z in range(n + 1):
        y = 1 - z
        known = sum(v * y**i * z**j for (i, j), v in all_sets.items() if i + j > c + 1)
        layer = sum(v * y**i * z**j for (i, j), v in hit.items() if i + j == c + 1)
        require(layer == 1 - z*z - known, "homogeneous completion")


def main():
    limit = 13
    # With a unique maximum split we have m>=2, and m=2 forces a star on B.
    catalog = rooted_trees(limit - 3)
    stats = Counter()
    for n in range(4, limit + 1):
        for m in range(2, n // 2 + 1):
            big = n - m
            large = [((),) * (big - 1)] if m == 2 else catalog[big]
            for i, a in enumerate(catalog[m]):
                for b in large[i if m == big else 0:]:
                    c = max(map(order, a + b))
                    if c < m:
                        check_pair(a, b, c, stats)
    print(f"All unique maximum splits through order {limit}")
    print(dict(sorted(stats.items())))
    require(stats["short case"] and stats["correction tests"], "coverage")


if __name__ == "__main__":
    main()
