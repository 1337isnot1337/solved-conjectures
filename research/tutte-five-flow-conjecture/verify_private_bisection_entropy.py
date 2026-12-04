"""Check the finite-girth matching bound and the physical two-sign fibers."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product


def multiply(first, second):
    result = [0] * (len(first) + len(second) - 1)
    for i, a in enumerate(first):
        for j, b in enumerate(second):
            result[i + j] += a * b
    return result


def log_interval(x, terms=40):
    """Absolute tail of the atanh series, including negative arguments."""
    u = (x - 1) / (x + 1)
    center = 2 * sum(u ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    error = 2 * abs(u) ** (2 * terms + 1) / ((2 * terms + 1) * (1 - u * u))
    return center - error, center + error


def check_matching_bound():
    walks = [1] + [0] * 22
    moments = []
    for length in range(23):
        if length % 2 == 0:
            moments.append(walks[0])
        following = [0] * len(walks)
        for depth, count in enumerate(walks):
            if depth:
                following[depth - 1] += count
            if depth + 1 < len(walks):
                following[depth + 1] += count * (3 if depth == 0 else 2)
        walks = following
    assert moments == [
        1, 3, 15, 87, 543, 3543, 23823, 163719, 1143999,
        8099511, 57959535, 418441191,
    ]

    def evaluate(poly):
        return sum(value * moments[j] for j, value in enumerate(poly))

    nodes = [Fraction(i, 100) for i in (13, 111, 281, 478, 653, 764)]
    low = high = 0
    for z in nodes:
        lagrange = [1]
        slope = 0
        for w in nodes:
            if w != z:
                lagrange = multiply(lagrange, [-w / (z - w), 1 / (z - w)])
                slope += 1 / (z - w)
        square = multiply(lagrange, lagrange)
        moment_k = evaluate(multiply(square, [-z, 1]))
        moment_h = evaluate(square) - 2 * slope * moment_k
        assert moment_h > 0
        log_low, log_high = log_interval(z)
        low += moment_h * log_low + moment_k / z
        high += moment_h * log_high + moment_k / z
    assert Fraction(43763, 100000) < low <= high < Fraction(43765, 100000)
    lo2, hi2 = log_interval(Fraction(2))
    assert 2 * lo2 / 6 > Fraction(231, 1000)
    assert log_interval(Fraction(2049, 2048))[1] + 11 * hi2 / 1500 < Fraction(6, 1000)
    print("Exact rational certificate: 0.43763 < E(P) < 0.43765; both sign bounds pass.")


def flows(vertices, edges):
    """Choose cotree currents and recover tree currents from the leaves."""
    incident = [[] for _ in range(vertices)]
    for i, (a, b) in enumerate(edges):
        incident[a].append((b, i, 1))
        incident[b].append((a, i, -1))
    parent = {0: None}
    order = [0]
    for v in order:
        for w, i, sign in incident[v]:
            if w not in parent:
                parent[w] = (v, i, -sign)
                order.append(w)
    assert len(order) == vertices
    tree = {parent[w][1] for w in order[1:]}
    chords = [i for i in range(len(edges)) if i not in tree]
    for choice in product(range(1, 5), repeat=len(chords)):
        values = [0] * len(edges)
        divergence = [0] * vertices
        for i, val in zip(chords, choice):
            a, b = edges[i]
            values[i] = val
            divergence[a] += val
            divergence[b] -= val
        for w in reversed(order[1:]):
            v, i, sign = parent[w]
            values[i] = -sign * divergence[w] % 5
            if not values[i]:
                break
            divergence[v] += divergence[w]
        else:
            assert divergence[0] % 5 == 0
            yield values


def matching_fiber(repeated, edges):
    forced = [0] * len(repeated)
    optional = [[] for _ in repeated]
    for v, w in edges:
        a, b = repeated[v], repeated[w]
        pairs = [(i, j) for i, j in product(range(2), repeat=2)
                 if (a * (1 - 3 * i) + b * (1 - 3 * j)) % 5 == 0]
        if len(pairs) == 2:
            assert pairs == [(0, 0), (1, 1)] and a == -b % 5
            optional[v].append(w)
            optional[w].append(v)
        elif len(pairs) == 1:
            i, j = pairs[0]
            forced[v] += i
            forced[w] += j
        else:
            return 0
    if any(count > 1 for count in forced):
        return 0

    @cache
    def matchings(sites):
        if not sites:
            return 1
        v = min(sites)
        return sum(matchings(sites - {v, w}) for w in optional[v] if w in sites)

    return matchings(frozenset(v for v, count in enumerate(forced) if not count))


def check_fibers(name, vertices, edges):
    signed_representatives = (0, 1, -3, 3, -1)
    signatures = Counter()
    sign_map = {}
    for values in flows(vertices, edges):
        stars = [[] for _ in range(vertices)]
        for (v, w), val in zip(edges, values):
            stars[v].append(val)
            stars[w].append(-val % 5)
        repeated = tuple(next(a for a in star if star.count(a) == 2) for star in stars)
        signs = []
        for multiplier in (1, 2):
            sums = [sum(signed_representatives[multiplier * a % 5] for a in star)
                    for star in stars]
            assert set(sums) <= {-5, 5} and sum(sums) == 0
            signs.append(tuple(sums))
        signature = tuple(signs)
        assert sign_map.setdefault(signature, repeated) == repeated
        signatures[repeated] += 1
    assert sum(signatures.values()) > 0
    for word, count in signatures.items():
        assert matching_fiber(word, edges) == count
    print(f"{name}: {sum(signatures.values())} flows, {len(signatures)} exact matching fibers.")


def suppressed(vertices, edges, puncture):
    u, v = puncture
    rest = list(edges)
    rest.remove(puncture)
    for x in (u, v):
        incident = [edge for edge in rest if x in edge]
        assert len(incident) == 2
        ends = []
        for edge in incident:
            rest.remove(edge)
            ends.append(edge[1] if edge[0] == x else edge[0])
        assert ends[0] != ends[1]
        rest.append(tuple(ends))
    relabel = {x: i for i, x in enumerate(sorted(set(range(vertices)) - {u, v}))}
    return [(relabel[a], relabel[b]) for a, b in rest]


def main():
    check_matching_bound()
    cube = [(v, v ^ bit) for v in range(8) for bit in (1, 2, 4) if v < (v ^ bit)]
    petersen = ([(i, (i + 1) % 5) for i in range(5)] +
                [(i + 5, (i + 2) % 5 + 5) for i in range(5)] +
                [(i, i + 5) for i in range(5)])
    for name, n, edges in (("cube", 8, cube), ("Petersen", 10, petersen)):
        check_fibers(name, n, edges)
        check_fibers(f"{name} private", n - 2, suppressed(n, edges, edges[0]))


if __name__ == "__main__":
    main()
