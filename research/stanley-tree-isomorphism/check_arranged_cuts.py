"""Exact small tests for three-edge incidence recovery and branch reconstruction."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import isqrt


def require(value, what):
    if not value:
        raise AssertionError(what)


def full_rank(columns):
    """Incremental sparse elimination over Q, rejecting the first dependence."""
    pivots = {}
    for col in columns:
        work = {key: Fraction(x) for key, x in col.items() if x}
        while work:
            lead = min(work)
            factor = work[lead]
            if lead not in pivots:
                pivots[lead] = {k: x / factor for k, x in work.items()}
                break
            for key, v in pivots[lead].items():
                new = work.get(key, 0) - factor * v
                if new:
                    work[key] = new
                else:
                    work.pop(key, None)
        else:
            return False
    return True


def possible(n, r):
    """Quotients of order n with three edges and the required residues."""
    for a, b, c in product(range(1, n, r), repeat=3):
        d = n - a - b - c
        if a <= b <= c and d > 0:
            yield ("s", (d, a, b, c))
    for a, b, c in product(range(1, n, r), range(r, n, r), range(r, n, r)):
        d = n - a - b - c
        weights = a, b, c, d
        if d > 0 and weights <= weights[::-1]:
            yield ("p", weights)


@cache
def quotient_masks(shape):
    """Represent one side of each edge by a mask of quotient vertices."""
    kind, w = shape
    if kind == "s":
        return (2, 4, 8)
    return tuple((1 << i) - 1 for i in range(1, len(w)))


def weight(w, mask):
    return sum(x for i, x in enumerate(w) if (mask >> i) & 1)


def coarse(shape, cuts):
    """Contract all edges except cuts, then canonically arrange the quotient."""
    w = shape[1]
    masks = quotient_masks(shape)
    cells = Counter()
    for i, x in enumerate(w):
        pattern = sum(((masks[j] >> i) & 1) << k for k, j in enumerate(cuts))
        cells[pattern] += x
    return canonical(cells)


def canonical(cells):
    neighbors = {x: [y for y in cells if (x ^ y).bit_count() == 1] for x in cells}
    require(sum(map(len, neighbors.values())) == 2 * (len(cells) - 1), cells)
    for v, others in neighbors.items():
        if len(others) == 3:
            return ("s", (cells[v], *sorted(cells[w] for w in others)))
    v = next(x for x in cells if len(neighbors[x]) == 1)
    previous = None
    order = []
    while v is not None:
        order.append(cells[v])
        previous, v = v, next((x for x in neighbors[v] if x != previous), None)
    return "p", min(tuple(order), tuple(reversed(order)))


@cache
def equations(shape):
    """Unordered four parts and every two-edge quotient with a third split."""
    w = shape[1]
    out = Counter({("u", *sorted(w)): 1})
    for j, mask in enumerate(quotient_masks(shape)):
        a = weight(w, mask)
        split = min(a, sum(w) - a)
        pair = coarse(shape, tuple(i for i in range(3) if i != j))
        out[("p", *pair[1], split)] += 1
    return out


@cache
def rooted(n, r):
    """All rooted trees on n vertices with a multiple of r children at each site."""
    return tuple(x for x in families(n - 1, n - 1, r) if len(x) % r == 0)


def families(total, bound, r, minimum=None):
    if not total:
        yield ()
        return
    first = 1 if minimum is None else minimum[0]
    for size in range(first, min(total, bound) + 1, r):
        for child in rooted(size, r):
            item = size, child
            if minimum is None or item >= minimum:
                for rem in families(total - size, bound, r, item):
                    yield (child,) + rem


def examples(n, r):
    """Canonical trees rooted at the centroid or the centroid edge."""
    if n % 2 == 0 and (n // 2 - 1) % r == 0:
        halves = rooted(n // 2, r)
        for i, a in enumerate(halves):
            for b in halves[:i + 1]:
                yield True, normalize((a, b))
    for children in families(n - 1, (n - 1) // 2, r):
        if len(children) % r == 1:
            yield False, tuple(sorted(map(normalize, children)))


def normalize(tree):
    return tuple(sorted(map(normalize, tree)))


def branch_masks(tied, children):
    masks = []
    pos = int(not tied)

    def visit(node):
        nonlocal pos
        start = pos
        pos += 1
        for child in node:
            visit(child)
        masks.append((1 << pos) - (1 << start))

    for top in children:
        visit(top)
    return masks


def cuts_of(masks, n, k):
    for selected in combinations(masks, k):
        cells = Counter()
        for v in range(n):
            pattern = sum(((x >> v) & 1) << j for j, x in enumerate(selected))
            cells[pattern] += 1
        yield canonical(cells)


def feature(a, b, size_b):
    if a & b == b:
        return -size_b
    if a & b == a:
        return size_b
    return None


@cache
def contributions(shape):
    """Contributions to all moments using exactly the edges of this quotient."""
    w = shape[1]
    k = len(w) - 1
    all_bits = (1 << len(w)) - 1
    options = []
    for mask in quotient_masks(shape):
        options.append([(b, weight(w, b)) for b in (mask, mask ^ all_bits)
                        if 2 * weight(w, b) <= sum(w)])
    result = Counter()
    for i, anchors in enumerate(options):
        for a, s in anchors:
            others = [[f for b, j in opt if (f := feature(a, b, j)) is not None]
                      for h, opt in enumerate(options) if h != i]
            require(all(len(row) <= 1 for row in others), (shape, others))
            for args in product(*others):
                if k == 1:
                    result[s, 0, 0] += 1
                elif k == 2:
                    j, = args
                    for p, q in ((0, j), (j, 0), (j, j)):
                        result[s, p, q] += 1
                else:
                    j, l = args
                    result[s, j, l] += 1
                    result[s, l, j] += 1
    return result


def moments_from_quotients(counts):
    grams = Counter()
    for q, number in counts.items():
        for index, mult in contributions(q).items():
            grams[index] += mult * number
    return grams


def direct_moments(masks):
    result = Counter()
    for a in masks:
        v = Counter([0])
        for b in masks:
            if a != b and (f := feature(a, b, b.bit_count())) is not None:
                v[f] += 1
        for p, q in product(v, repeat=2):
            result[a.bit_count(), p, q] += v[p] * v[q]
    return result


def projection(rows, constraints):
    """Return a row-space solution matching the prescribed dot products."""
    basis = []
    for vector, value in zip(rows, constraints):
        v = list(map(Fraction, vector))
        y = Fraction(value)
        for b, target, norm in basis:
            u = sum(x * j for x, j in zip(v, b)) / norm
            v = [x - u * j for x, j in zip(v, b)]
            y -= u * target
        norm = sum(x * x for x in v)
        if norm:
            basis.append((v, y, norm))
        else:
            require(y == 0, "inconsistent linear constraints")
    response = [sum((b[i] * y / norm for b, y, norm in basis), Fraction(0))
                for i in range(len(rows[0]))]
    return response, len(basis)


def recover(n, grams, stats):
    """Run the decreasing-order tests using the moments alone."""
    totals = {s: grams[s, 0, 0] for s in range(1, n // 2 + 1) if grams[s, 0, 0]}
    nodes = [(n, (), totals, [])]
    for s, number in sorted(totals.items(), reverse=True):
        sites = []
        for h, (size, _, desc, children) in enumerate(nodes):
            copies = desc.get(s, 0) - sum(nodes[c][2].get(s, 0) for c in children)
            require(copies >= 0, "negative number of sites")
            sites.extend([h] * copies)
        require(len(sites) == number, "site count")
        ancestors = [(0,) if h == 0 else (nodes[h][0],) + nodes[h][1] for h in sites]
        labels = sorted(set().union(*ancestors))
        rows = [[int(label in anc) for anc in ancestors] for label in labels]
        below = [j for j in totals if j < s]
        vectors = {}
        for j in below:
            vectors[j], rank = projection(rows, [grams[s, -j, i] for i in labels])
        residual = {(i, j): grams[s, -i, -j]
                    - sum(x * y for x, y in zip(vectors[i], vectors[j]))
                    for i in below for j in below}
        if any(residual.values()):
            pair = next(((a, b) for a, b in combinations(range(number), 2)
                         if sites[a] == sites[b]), None)
            if rank != number - 1 or pair is None:
                return None
            stats["sibling steps"] += 1
            a, b = pair
            j = next(j for j in below if residual[j, j])
            delta = isqrt(int(2 * residual[j, j]))
            require(delta * delta == 2 * residual[j, j], "sibling square")
            for i in below:
                vectors[i][a] += residual[i, j] / delta
                vectors[i][b] -= residual[i, j] / delta
        for key, h in enumerate(sites):
            desc = {i: vectors[i][key] for i in below}
            require(all(x >= 0 and x.denominator == 1 for x in desc.values()),
                    "nonintegral counts")
            nodes[h][3].append(len(nodes))
            nodes.append((s, ancestors[key], {i: int(x) for i, x in desc.items()}, []))

    def tree(i):
        return tuple(sorted(tree(j) for j in nodes[i][3]))

    return (2 * max(totals) == n, tree(0))


def check_example(n, exemplar, stats):
    tied, children = exemplar
    masks = branch_masks(tied, children)
    edges = masks[:-1] if tied else masks
    require(len(edges) == n - 1, "edge list")
    counts = Counter(q for k in (1, 2, 3) for q in cuts_of(edges, n, k))
    grams = moments_from_quotients(counts)
    require(grams == direct_moments(masks), "three-edge moments")
    lhs, rhs = Counter(), Counter()
    singles = Counter()
    for q, amount in counts.items():
        w = q[1]
        if len(w) == 2:
            singles[min(w)] += amount
        elif len(w) == 4:
            stats["three-edge cuts"] += amount
            for key, mult in equations(q).items():
                if key[0] == "p":
                    lhs[key] += amount * mult
    for q, amount in counts.items():
        w = q[1]
        if len(w) != 3:
            continue
        for j, num in singles.items():
            rhs[("p", *w, j)] += amount * (
                num - sum(min(a, n - a) == j for a in (w[0], w[-1])))
    require(lhs == rhs, "two-edge marginal equations")
    recovered = recover(n, grams, stats)
    stats["trees"] += 1
    if tied:
        stats["balanced"] += 1
    if recovered is not None:
        require(recovered == (tied, normalize(children)), "wrong reconstruction")
        stats["reconstructed"] += 1


def main():
    stats = Counter()
    for r in (2, 3, 4, 5):
        for n in range(r + 2, 41, r):
            shapes = tuple(possible(n, r))
            require(full_rank(map(equations, shapes)), ("column dependence", n, r))
            stats["systems"] += 1
            stats["columns"] += len(shapes)
        for n in range(2, 21, r):
            for exemplar in examples(n, r):
                check_example(n, exemplar, stats)
    require(stats["sibling steps"] > 0, "no sibling example")
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
