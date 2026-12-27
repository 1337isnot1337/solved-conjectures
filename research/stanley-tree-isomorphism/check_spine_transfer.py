"""Check the reduced-edge polynomial and the path transfer by exact arithmetic."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def canonical(tree):
    def root(u, parent):
        return tuple(sorted(root(v, u) for v in tree[u] if v != parent))
    return min(root(v, None) for v in range(len(tree)))


def trees(limit):
    """Generate all unlabeled trees of maximum degree at most three."""
    layer = {(): ((),)}
    for n in range(1, limit + 1):
        yield from layer.values()
        if n == limit:
            break
        larger = {}
        for tree in layer.values():
            for i, adjacent in enumerate(tree):
                if len(adjacent) < 3:
                    new = tree[:i] + (adjacent + (n,),) + tree[i + 1:] + ((i,),)
                    larger[canonical(new)] = new
        layer = larger


def reduce_tree(tree):
    result = []
    for i, neighbors in enumerate(tree):
        if len(neighbors) == 2:
            continue
        for j in neighbors:
            prev, size = i, 1
            while len(tree[j]) == 2:
                a, b = tree[j]
                prev, j = j, b if a == prev else a
                size += 1
            if i < j:
                result.append((i, j, size))
    return result


def forests(tree):
    """The larger endpoint of each edge was added after its parent."""
    parent = [min(neighbors) for neighbors in tree]
    n = len(tree)
    counts = Counter()
    for mask in range(1 << (n - 1)):
        sizes = [1] * n
        parts = []
        for i in range(n - 1, 0, -1):
            if mask & (1 << (i - 1)):
                sizes[parent[i]] += sizes[i]
            else:
                parts.append(sizes[i])
        counts[tuple(sorted([sizes[0]] + parts))] += 1
    return counts


def edge_polynomial(edges, hubs):
    polynomial = Counter()
    for mask in range(1 << len(edges)):
        degree = Counter()
        length = 0
        for i, (u, v, d) in enumerate(edges):
            if mask & (1 << i):
                degree[u] += 1
                degree[v] += 1
                length += d
        p = len(degree) - mask.bit_count()
        full = sum(degree[v] == 3 for v in hubs)
        empty = sum(degree[v] == 0 for v in hubs)
        polynomial[length, p, full, empty] += (-1) ** mask.bit_count()
    return {key: value for key, value in polynomial.items() if value}


def check_substitution(unmarked, edges, n, r):
    """Compute phi(z^k) by iterating z*f=A*f-phi(f), then evaluate ordinary U."""
    for x, w, y, t in ((2, 5, 7, 6), (3, -4, 5, 3), (-2, 3, -1, 8)):
        labels = (0, 1, x)
        weights = (t, y, w)
        value = [None]
        coeffs = [1, 1, 1]
        for _ in range(n):
            current = sum(a * b for a, b in zip(coeffs, weights))
            value.append(current)
            coeffs = [lam * a - current for lam, a in zip(labels, coeffs)]
        lhs = sum(c * prod(value[i] for i in parts) for parts, c in unmarked.items())
        d = x - 1
        b = d * (1 + t // x) + y
        c = d * (1 + t) - w
        rhs = sum(z * x**length * (-w)**p * b**u * c**v * y**(r + 1 - p - u - v)
                  for (length, p, u, v), z in edges.items())
        require(d**r * lhs == rhs, ("transfer", n, r, x, w, y, t))


def bag_test(edges, hubs, poly):
    bags = {h: [] for h in hubs}
    trunk = {h: [] for h in hubs}
    distances = []
    for i, j, d in edges:
        if i in hubs and j in hubs:
            trunk[i].append(j)
            trunk[j].append(i)
            distances.append(d)
        else:
            bags[i if i in hubs else j].append(d)
    predicted = Counter({(sum(distances), 0): (-1) ** (len(hubs) - 1)})
    for bag in bags.values():
        new = Counter()
        for k in range(1 << len(bag)):
            power = sum(d for i, d in enumerate(bag) if k & (1 << i))
            for (length, b), z in predicted.items():
                new[length + power, b + (k.bit_count() == len(bag))] += (
                    z * (-1) ** k.bit_count())
        predicted = new
    actual = Counter({(length, u): z for (length, p, u, v), z in poly.items()
                      if p == 1 and v == 0})
    require(predicted == actual, ("bags", bags))
    if not all(bags.values()):
        return None
    pos = next(i for i in hubs if len(trunk[i]) == 1)
    ordered = [pos]
    while len(ordered) < len(hubs):
        ordered.append(next(j for j in trunk[pos] if j not in ordered))
        pos = ordered[-1]
    weights = {frozenset((u, v)): d for u, v, d in edges}
    lengths = [weights[frozenset(pair)] for pair in zip(ordered, ordered[1:])]
    return lengths, [bags[i] for i in ordered]


def check_intervals(poly, lengths, bags):
    """Verify the convolution for arbitrary spacings and both end orientations."""
    for x, b in ((F(2), F(3)), (F(3), F(5))):
        def factors(distances, labels):
            u, v = (x**i for i in labels[0])
            denominator = 1 - u - v + b*u*v
            out = [F(1)]
            for length, (i,) in zip(distances, labels[1:-1]):
                denominator *= x**length * (1 - b*x**i)
                out.append((1 - x**i) / denominator)
            return out

        left = factors(lengths, bags)
        right = factors(lengths[::-1], bags[::-1])
        observed = Counter()
        for (d, p, u, v), z in poly.items():
            if p == 1:
                observed[v] += z * x**d * b**u
        for k in range(len(bags) - 1):
            expected = sum(left[i] * right[k-i] for i in range(k+1))
            require((-1)**k * observed[k] == expected * observed[0],
                    ("interval product", lengths, bags, k))


def sample_trunk(lengths, bags):
    """Build an edge list directly for cases with repeated end lengths."""
    edges = [(j, j+1, d) for j, d in enumerate(lengths)]
    leaf = len(bags)
    for i, bag in enumerate(bags):
        for d in bag:
            edges.append((i, leaf, d))
            leaf += 1
    return edge_polynomial(edges, set(range(len(bags))))


def check_paths(poly, l, bags):
    """Check all correlation polynomials coefficient by coefficient."""
    r = len(bags)
    for k in range(2, r + 1):
        expected = Counter()
        for i in range(r - k + 1):
            for a, b in product([0] + bags[i], [0] + bags[i + k - 1]):
                expected[(k - 1) * l + a + b] += (-1) ** (k - 1 + (a > 0) + (b > 0))
        got = Counter({d: z for (d, p, u, v), z in poly.items()
                       if p == 1 and u == 0 and v == r - k})
        require(expected == got, ("path", bags, k))


def evaluate(poly, x, a, b, c):
    return sum(z * x**d * a**p * b**u * c**v for (d, p, u, v), z in poly.items())


def transfer(l, bags, x, a, b, c):
    """Independent two-state product before dividing by twig factors."""
    def endpoint(bag):
        i, j = (x**v for v in bag)
        return c - a*(i+j) + a*i*j, 1 - i - j + b*i*j

    h, k = endpoint(bags[0])
    for (u,) in bags[1:-1]:
        z = x**u
        k *= -a * x**l
        h, k = h*(c-a*z) + k*(1-z), h*(1-z) + k*(1-b*z)/a
    p, q = endpoint(bags[-1])
    return h*p - a*x**l*k*q


def variation(l, bags, x, s, q):
    """Differentiate by interpolation, then compare to the cross-projection sum."""
    n = len(bags) - 2
    T = x**l
    delta = -T/(s*q)
    a = -delta*(s-1)*(q-1)
    c = a + delta
    scale = delta**n * prod(1 - x**j for bag in bags for j in bag)

    def derivative(order):
        vals = [transfer(l, order, x, a, 1 + delta*(i+1)/T, c)/scale
                for i in range(n + 3)]
        # Coefficient of epsilon in the Newton forward interpolant at zero.
        total = F(0)
        for i in range(1, n + 3):
            vals = [b - a for a, b in zip(vals, vals[1:])]
            total += (-1)**(i-1) * vals[0]/i
        return total

    other = [bags[0]] + bags[2:-1] + [bags[1], bags[-1]]

    def terms(order, left, right):
        g = [x**i/(1 - x**i) for (i,) in order[1:-1]]
        return sum(z * prod(left + v for v in g[:i]) * prod(right + v for v in g[i+1:])
                   for i, z in enumerate(g))

    def projection(bag, j, k):
        u, v = (x**i for i in bag)
        f = 1/((1-u)*(1-v))
        return delta*T*(k-1)/k*(j-1 + f - u*v*f + u*v*f/j)

    def cross(j, k):
        return (projection(bags[0], j, k) * projection(bags[-1], k, j)
                * (terms(bags, j, k) - terms(other, j, k)))

    norms = prod((T*(j-1)/j)**2 - a*T for j in (s, q))
    predicted = -a*T*(cross(s, q) + cross(q, s))/norms
    require(predicted == derivative(bags) - derivative(other), ("variation", l, bags))
    return predicted != 0


def main():
    stats = Counter()
    for tree in trees(12):
        hubs = {i for i, adj in enumerate(tree) if len(adj) == 3}
        if len(hubs) < 2:
            continue
        edges = reduce_tree(tree)
        poly = edge_polynomial(edges, hubs)
        unmarked = forests(tree)
        check_substitution(unmarked, poly, len(tree), len(hubs))
        stats["trees"] += 1
        stats["forests"] += sum(unmarked.values())
        stats["edge subsets"] += 1 << len(edges)
        shape = bag_test(edges, hubs, poly)
        if shape:
            lengths, bags = shape
            check_intervals(poly, lengths, bags)
            stats["interval tests"] += 1
            if len(set(lengths)) != 1:
                continue
            l = lengths[0]
            check_paths(poly, l, bags)
            point = tuple(map(F, (2, -3, 7, 11)))
            require(evaluate(poly, *point) == transfer(l, bags, *point), "matrix")
            stats["path trunks"] += 1
            if len(bags) > 3:
                stats["nonzero variations"] += variation(l, bags, F(2), F(3), F(5))
    for bags in ([[1, 3], [2], [4], [2], [1, 3]],
                 [[1, 3], [1], [3], [2], [4], [2, 4]],
                 [[3, 3], [3], [1], [3], [3], [3, 3]]):
        lengths = list(range(1, len(bags)))
        check_intervals(sample_trunk(lengths, bags), lengths, bags)
        stats["extra interval tests"] += 1
    for n in range(2, 10):
        for l in (1, 3):
            for end in ([1, 3], [2, 5]):
                bags = [[1, 3]] + [[1 + i * i % 5] for i in range(n)] + [end]
                stats["nonzero variations"] += variation(l, bags, F(2), F(3), F(5))
                stats["longer comparisons"] += 1
    require(stats["nonzero variations"] > 0, "nontrivial coverage")
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
