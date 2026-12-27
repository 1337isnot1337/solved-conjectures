"""Independent finite checks for MOMENTS and FOUR-BLOCKS. Python 3.10+, no packages."""
from collections import Counter
from itertools import combinations, permutations, product
from math import prod

SIGNS = (-1, 1)


def coefficient(n, edges, identify=None):
    """Multiply the edge differences in base-three exponent encoding. Root is 0."""
    representative = list(range(n))
    if identify is not None:
        a, b = sorted(identify)
        representative[b] = a
    labels = sorted(set(representative))
    place = [0 if i == 0 else 3 ** (labels.index(i) - 1) for i in representative]
    polynomial = {0: 1}
    for u, v in edges:
        new = Counter()
        for monomial, weight in polynomial.items():
            for digit, sign in ((place[u], 1), (place[v], -1)):
                if digit and (monomial // digit) % 3 < 2:
                    new[monomial + digit] += weight * sign
        polynomial = {t: c % 3 for t, c in new.items() if c % 3}
    return polynomial.get(3 ** (len(labels) - 1) - 1, 0)


def counts(n, edges, signed=True):
    """Sum signs over edge directions for each divergence vector with root deleted."""
    table = Counter()
    for signs in product(SIGNS, repeat=len(edges)):
        b = [0] * n
        for (u, v), sign in zip(edges, signs):
            b[u] += sign
            b[v] -= sign
        table[tuple(x % 3 for x in b[1:])] += prod(signs) if signed else 1
    return table


def contraction_form(n, edges):
    """Reconstruct B from diagonal contractions by polarization."""
    dist = [[0] * n for _ in range(n)]
    for i, j in combinations(range(n), 2):
        dist[i][j] = dist[j][i] = coefficient(n, edges, (i, j))
    matrix = [[2 * (dist[0][i] + dist[0][j] - dist[i][j]) % 3
               for j in range(n)] for i in range(n)]

    def value(u, v):
        return sum(x * y * matrix[i][j] for i, x in enumerate(u)
                   for j, y in enumerate(v)) % 3

    for i, j in combinations(range(n), 2):
        assert coefficient(n, edges + ((i, j), (i, j))) == dist[i][j]
    return value


def vec(n, i, j):
    return tuple(int(v == i) - int(v == j) for v in range(n))


def signs_of_permutation(p):
    return (-1) ** sum(a > b for a, b in combinations(p, 2))


def check_star(edges, value):
    # Add a fifth neighbour at label 4 to the list 0,1,2,3. The star centre is 5.
    spokes = tuple((5, i) for i in range(5))
    top = [coefficient(6, edges + subset) for subset in combinations(spokes, 4)]
    alt = value(vec(5, 0, 1), vec(5, 2, 3))
    for p in permutations(range(5)):
        i, j, k, l, _ = p
        entry = value(vec(5, i, j), vec(5, k, l))
        if not any(top):
            assert entry == signs_of_permutation(p) * alt % 3
    return not any(top), alt != 0


def check_formulas():
    stats = Counter()
    for n in range(2, 6):
        complete = tuple(combinations(range(n), 2))
        for width in (2 * n - 2, 2 * n - 4):
            for edges in combinations(complete, width):
                table = counts(n, edges)
                if width == 2 * n - 2:
                    top = coefficient(n, edges)
                    for b in product(range(3), repeat=n - 1):
                        assert table[b] % 3 == top
                        stats['top boundaries'] += 1
                    continue
                value = contraction_form(n, edges)
                a = tuple(sum(i in e for e in edges) - 1 for i in range(n))
                aa = value(a, a)
                for b in product(range(3), repeat=n - 1):
                    u = (0,) + b
                    assert (2 * table[b] - value(u, u) + aa) % 3 == 0
                    stats['quadratic boundaries'] += 1
                # Fixing all unused signs and summing is independent of the polynomial.
                extra = tuple(edge for edge in complete if edge not in edges)
                sizes = counts(n, extra, False)
                total = sum(num * table[tuple(-x % 3 for x in b)] for b, num in sizes.items())
                pairs = [vec(n, *edge) for edge in extra]
                expected = sum(value(x, x) for x in pairs) - aa
                assert (2 * total - 2 ** len(extra) * expected) % 3 == 0
                stats['averages'] += 1
                if n == 5:
                    zero, nontrivial = check_star(edges, value)
                    stats['stars checked'] += 1
                    if zero:
                        stats['stars with four-spoke sums zero'] += 1
                        if nontrivial:
                            stats['nonzero alternating cases'] += 1
    print('coefficient checks', dict(sorted(stats.items())))


def block_table():
    edges = tuple(combinations(range(4), 2))
    totals = Counter()
    signed = Counter()
    for links in product(SIGNS, repeat=4):
        moments = Counter()
        for directions in product(SIGNS, repeat=6):
            b = list(links)
            for (i, j), sign in zip(edges, directions):
                b[i] += sign
                b[j] -= sign
            if any(x % 3 for x in b):
                continue
            totals[links] += 1
            moments[None] += prod(directions)
            for e, sign in zip(edges, directions):
                moments[e] += sign * prod(directions)
        assert totals[links] == (4 if sum(links) == 0 else 0)
        assert not moments[None]
        for a, b in edges:
            c, d = sorted(set(range(4)) - {a, b})
            ok = links[a] != links[b] and links[c] != links[d]
            assert abs(moments[a, b]) == (2 if ok else 0)
            if ok:
                signed.setdefault((a, b), moments[a, b] * links[c])
                assert signed[a, b] == moments[a, b] * links[c]
        signed[links] = moments[0, 1]
    print('all 16 link assignments and six single omissions checked')
    return totals, signed


def example(totals, signed):
    # Terminal U points to each block at 0, each block points from 1 to V.
    # Each cyclic link goes from 3 of its block to 2 of the next block.
    count = weighted = 0
    for links in product(SIGNS, repeat=15):
        a, b, cycle = links[:5], links[5:10], links[10:]
        if sum(a) % 3 or sum(b) % 3:
            continue
        local = [(-a[i], b[i], -cycle[i-1], cycle[i]) for i in range(5)]
        count += prod(totals[t] for t in local)
        weighted += prod(links) * prod(signed[t] for t in local)
    assert count and abs(weighted) == 640 and weighted % 3
    print('22 vertices, 45 edges, orientations', count, 'signed sum at size 40', weighted)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    check_formulas()
    example(*block_table())
