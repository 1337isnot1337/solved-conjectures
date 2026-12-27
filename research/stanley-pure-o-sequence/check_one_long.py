"""Small exact cross-checks for the two-ended series formula. Python 3.12."""

from collections import Counter
from itertools import combinations, product

from check_dual_boxes import binary_bases, multiply_binomial, require, subsets


def left(n, axes):
    return {u for u in product(range(n + 1), repeat=axes) if sum(u) <= n}


def downward(mon):
    return set(product(*(range(x + 1) for x in mon)))


def below(x, y):
    return all(i <= j for i, j in zip(x, y, strict=True))


def degree(family):
    return Counter(map(sum, family))


def mode_pair(ideal, marked):
    dist = Counter(min(sum(v) - sum(u) for v in marked if below(u, v))
                   for u in ideal)
    return degree(ideal), dist


def lifted(marked, d, w):
    generators = {v + (w + d - 1 - sum(v),) for v in marked}
    require(all(min(g) >= 0 and sum(g) == w + d - 1 for g in generators), "lift")
    return set.union(*(downward(g) for g in generators))


def difference(h):
    return Counter({i: h[i] - h[i - 1] for i in range(max(h) + 2)
                    if h[i] != h[i - 1]})


def ends(p, b, d, w):
    out = p.copy()
    out.subtract({w + d - i: c for i, c in b.items()})
    return out


def marked_checks():
    total = 0
    for ideal in subsets(left(2, 2)):
        if not ideal or not all(downward(v) <= ideal for v in ideal):
            continue
        maxima = {v for v in ideal if not any(v != u and below(v, u) for u in ideal)}
        for extra in subsets(ideal - maxima):
            marked = maxima | extra
            p, b = mode_pair(ideal, marked)
            for d, w in product((2, 4), (1, 2, 7)):
                h = degree(lifted(marked, d, w))
                require(difference(h) == ends(p, b, d, w), "marked", marked, d, w)
                total += 1
    print("Marked-family and weight choices:", total)


def overlap_checks():
    total = 0
    for u, ell, n, m, w in product(range(1, 5), range(1, 4),
                                    (1, 2), (1, 2), (1, 3, 9)):
        d = u + ell
        for i in range(u):
            projected = {v + y + (t,) for v in left(i, n) for y in left(ell, m)
                         for t in range(u - i + 1)}
            marks = {v for v in projected if sum(v[:n]) == i and v[-1] == u - i}
            p, b = mode_pair(projected, marks)
            original = lifted(marks, d, w)
            a = {v + (0, 0) for v in original}
            other = {v[:-2] + (0, 0) + v[-2:] for v in original}
            common = {v + y + (0,) * 4 for v in left(i, n) for y in left(ell, m)}
            require(a & other == common, "intersection", u, ell, i)
            require(max(map(sum, common)) <= d - 1, "degree")
            expected = ends(p, b, d, w)
            expected.update(expected.copy())
            expected.subtract(difference(degree(common)))
            require(difference(degree(a | other)) == expected, "union")
            total += 1
    print("Two-copy overlap and numerator checks:", total)


def span_poly(bases, weights, e, root):
    """Enumerate sets of individual copies whose support with root contains a basis."""
    atoms = [j for j, w in enumerate(weights) if j != e for _ in range(w)]
    out = Counter()
    for mask in subsets(range(len(atoms))):
        points = {atoms[i] for i in mask} | root
        if any(b <= points for b in bases):
            multiply_binomial(out, len(atoms) - len(mask), len(mask) + len(root) - len(bases[0]), 1)
    return out


def pair_checks():
    count, accepted, outside, powers = 0, 0, 0, 0
    instances = [(p, list(map(frozenset, combinations(range(p), m))))
                 for p in range(3, 7) for m in range(2, p)]
    instances.append((7, binary_bases(tuple(range(1, 8)), 3)))
    for p, bases in instances:
        m = len(bases[0])
        # Connected simplifications with a distinguished point of index zero.
        for other in product(range(1, 4), repeat=p - 1):
            if sum(other) > 9:
                continue
            weights = (1,) + other
            d = sum(other) - m + 1
            b = max(other)
            j = weights.index(b, 1)
            def size(s):
                return sum(weights[i] for i in s)

            basis = min((s for s in bases if {0, j} <= s), key=size)
            flat = {i for i in range(1, p) if (basis - {0}) | {i} not in bases}
            require(basis - {0} <= flat and 0 not in flat, "hyperplane")
            v, u = size(basis) - m, size(flat) - m + 1
            require(u >= b - 1 and d - u >= 1, "range", basis)
            require(all(weights[i] <= d - v for i in basis - {0, j}), "exchange", basis)
            starts = [size(s) for s in subsets(set(range(1, p)) - flat)]
            require({k + i for k in starts for i in range(u + 1)}
                    == set(range(d + 1)), "coverage")
            y = span_poly(bases, weights, 0, {0})
            x = span_poly(bases, weights, 0, set())
            bpoly = Counter({d - i: y[i] - x[i] + x[i - 1] for i in range(d + 1)})
            for w in (1, 2, 3):
                h = span_poly(bases, (w,) + other, -1, set())
                require(difference(h) == ends(y, bpoly, d, w), "two ends", other, w)
                powers += 1
            if 2 * b <= d + 2:
                accepted += 1
            else:
                outside += 1
            count += 1
    require(accepted > 0 and outside > 0, "scope")
    print("Weight inputs:", count, "within bound:", accepted, "outside:", outside)
    print("Spanning-set checks at three lengths:", powers)


if __name__ == "__main__":
    marked_checks()
    overlap_checks()
    pair_checks()
