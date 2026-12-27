"""Exact checks for the triangle-free independent-set ratio. Python 3.10+."""

from fractions import Fraction as Q
from itertools import combinations


def verify_constants():
    x, z = Q(19, 200), Q(219, 200)
    c, b = Q(433, 80), Q(7, 80)

    def loss(d):
        return c + 7 * x + Q(d, 2) * (z ** (2 * d - 2) + 2 * x * z ** (d - 1))

    slack = [6 * z**d + b * 2**d - loss(d) for d in range(8)]
    assert min(slack) > 0 and b * 2**8 > loss(8)
    assert Q(9, 8) * z * z < 2
    assert 13 + c + b == Q(1480, 80)
    assert (1040 + 7 * 10) * 4 == 3 * 1480
    s = Q(1)
    weights = [10000]
    for d in range(1, 27):
        s = (1 + d * (d - 1) * s) / (1 + d * d)
        weights.append((10000 + d * (d - 1) * weights[-1]) // (1 + d * d))
        assert Q(1, 10) < Q(weights[-1], 10000) <= s
    drops = [a - b for a, b in zip(weights, weights[1:])]
    assert drops == sorted(drops, reverse=True) and min(weights) == 1011
    print("Minimum low-degree slack", min(slack), "and s(26)", float(s))
    weights = [10**6]
    for d in range(1, 43):
        weights.append((10**6 + d * (d - 1) * weights[-1]) // (1 + d * d))
    assert weights[26:29] == [101777, 99243, 96850] and weights[-1] == 73277
    drops = [a - b for a, b in zip(weights, weights[1:])] + [1240]
    assert drops == sorted(drops, reverse=True)
    for d, f in enumerate(weights):
        assert f >= 99087 + 2690 * (27 - d) + 1450 * max(d - 32, 0)
    # In the linear tail, check the quadratic slack and its two differences.
    def tail(d):
        return 10**6 + d * (d - 1) * 1240 - (d + 1) * (73277 - 1240 * (d - 42))

    assert tail(43) > 0 and tail(45) - tail(44) > tail(44) - tail(43) > 0
    assert [D for D, *_ in tests] == [29, 30, 32]
    for D, w, A, B in tests:
        # These guards justify the monotone weight and the common tail test.
        assert w == sorted(w, reverse=True) and w[4:] == [0]*6
        assert A <= 526496 and B >= 7270
        slack = []
        for d in range(10):
            F = 6 * z**d - 7 * x - Q(d, 2) * (z**(2*d-2) + 2*x*z**(d-1))
            debit = d * branches(d) * w[max(0, d - 1)]
            credit = max(D - d, 0) * w[d]
            slack.append(10**5 * F + B * 2**d + debit - credit - A)
        assert min(slack) > 0
        if D == 30:
            assert min(slack) == Q(450237, 32000) and slack.index(min(slack)) == 3
            assert (1300000 + A + B, B, w[0]) == (2*916744, 2*3644, 4*121)
        print("D", D, "minimum scaled slack", min(slack), "at degree", slack.index(min(slack)))
    assert 526496 + 700000 * x + 450000 * (z**16 + 2*x*z**8) < 7270 * 2**9
    assert Q(10, 9) * Q(6, 5) < 2 and z*z <= Q(6, 5)
    assert 14592 * 10**6 <= 150688 * 96850
    assert 14592 * 299 <= 150688 * 29 < 14592 * 300
    # Independence 30 forces zero excess at D = 30. The next order
    # fails this scalar test. Independence at least 31 uses the density test.
    assert 4 * 3644 * 309 <= (3 * 916744 - 4 * 650000) * 30 < 4 * 3644 * 310
    assert 309 <= 10 * 31
    # At density 1/10 the two average-degree tests overlap.
    assert Q(100000 - 98818, 1450) < (Q(149380, 10) - 14540) / 472
    return weights


tests = [
    (29, [492, 492, 492, 297] + [0]*6, 526496, 7296),
    (30, [484, 484, 484, 292] + [0]*6, 526200, 7288),
    (32, [472, 472, 472, 282] + [0]*6, 525650, 7270),
]


def check_order():
    """Recheck each edge count directly, independently of the Lean endpoint test."""
    # Stage a gives L*n <= 5*e + M for every graph with independence at most a.
    # The first row is five times the edge bound with a = 11.
    rows = [
        (30, 715), (33, 902), (37, 1164), (40, 1410), (44, 1750),
        (49, 2208), (54, 2730), (59, 3320), (65, 4080), (72, 5048),
        (80, 6265), (89, 7781), (99, 9648), (110, 11925), (122, 14684),
        (135, 17995), (150, 22185), (167, 27425), (208, 40459),
    ]
    assert len(rows) == 29 - 11 + 1 and rows[0] == (5*6, 5*13*11)
    tested = 0
    for a, ((L, M), (l, m)) in enumerate(zip(rows, rows[1:]), 12):
        # The elementary order cap is a*(a+3)//2 and each degree is at most a.
        # Order zero satisfies the line automatically. Check all feasible
        # integer edge counts below the new line by balancing the degrees.
        for n in range(1, a*(a+3)//2 + 1):
            for e in range(n*a//2 + 1):
                if l*n <= 5*e + m:
                    break
                t, high = divmod(2*e, n)
                squares = (n-high)*t*t + high*(t+1)**2
                # Summing the old line over all closed-neighbourhood deletions
                # would require the reverse weak inequality.
                assert L*(n*(n-1)-2*e) > 5*(n*e-squares) + M*n, (a, n, e)
                tested += 1
    assert tested == 6_344_576
    L, M = rows[-1]
    assert (2*L - 5*29)*298 <= 2*M < (2*L - 5*29)*299
    print("Edge certificate checked", tested, "violating edge counts over", len(rows)-1, "steps.")


def branches(d):
    return 2 ** max(d - 1, 0) - 1


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def check_moves(g, residual):
    """Check each marked insertion and both directions of the counting argument."""
    counts = [0] * len(g)
    capacity = [0] * len(g)
    by_degree = [0] * len(g)
    for I, H in residual.items():
        for v in bits(H):
            d = (H & g[v]).bit_count()
            capacity[d] += g[v].bit_count() - d
            if not d:
                continue
            by_degree[d - 1] += d * branches(d)
            for u in bits(H & g[v]):
                options = H & g[u] & ~(1 << v)
                B = options
                while B:
                    J = I | B
                    assert J & ~g[u] == I and J & g[u] == B
                    assert residual[J] >> v & 1 and not residual[J] >> u & 1
                    assert (residual[J] & g[v]).bit_count() < d
                    counts[d - 1] += 1
                    B = (B - 1) & options
    # Indicator weights of all initial segments generate the decreasing weights.
    for k in range(1, len(g) + 1):
        assert sum(by_degree[:k]) <= sum(counts[:k]) <= sum(capacity[:k])
    assert sum(counts) == sum(capacity)
    return sum(counts)


def graphs(n):
    """All labelled triangle-free graphs, adding independent neighbourhoods."""
    if n == 0:
        yield []
        return
    for g in graphs(n - 1):
        for mask in range(1 << (n - 1)):
            if any(mask >> i & 1 and mask & a for i, a in enumerate(g)):
                continue
            yield [a | ((mask >> i & 1) << (n - 1)) for i, a in enumerate(g)] + [mask]


def check(g, weights, *, tight=False):
    n = len(g)
    edges = [(i, j) for i, j in combinations(range(n), 2) if g[i] >> j & 1]
    assert all(g[i] & g[j] == 0 for i, j in edges)
    residual, degrees = {}, {}
    for m in range(1 << n):
        if any(m >> i & 1 and m >> j & 1 for i, j in edges):
            continue
        h = sum(1 << i for i in range(n) if not m & (g[i] | 1 << i))
        residual[m] = h
        degrees[m] = [(g[i] & h).bit_count() for i in range(n) if h >> i & 1]
    a = max(m.bit_count() for m in residual)
    assert 6 * n <= len(edges) + 13 * a
    assert sum(weights[row.bit_count()] for row in g) <= 10**6 * a
    if tight:
        assert (n, len(edges), a) == (13, 26, 4)
        assert 6 * n == len(edges) + 13 * a
    mass = sum(m.bit_count() for m in residual)
    count = len(residual)
    assert sum(map(len, degrees.values())) == mass
    assert sum(2**d for row in degrees.values() for d in row) == n * count - mass
    assert 1480 * mass < (1040 * a + 7 * n) * count

    # Integrate deletion by brute force over all J contained in I.
    # Both calculations use the same integer scale, without floating point.
    scale = 200 ** (2 * n)
    direct_v = direct_e = predicted_v = upper_e = 0
    for m, ds in degrees.items():
        j = m
        while True:
            w = (
                181 ** j.bit_count()
                * 19 ** (m ^ j).bit_count()
                * 200 ** (2 * n - m.bit_count())
            )
            direct_v += w * len(degrees[j])
            direct_e += w * sum(degrees[j])  # twice the edge count
            if not j:
                break
            j = (j - 1) & m
        predicted_v += m.bit_count() * 19 * (scale // 200)
        for d in ds:
            predicted_v += 219**d * 200 ** (2 * n - d)
            if d:
                upper_e += d * (
                    219 ** (2 * d - 2) * 200 ** (2 * n - 2 * d + 2)
                    + 38 * 219 ** (d - 1) * 200 ** (2 * n - d)
                )
    assert predicted_v == direct_v and upper_e >= direct_e
    assert (
        13 * a * count * scale
        >= 13 * mass * 181 * (scale // 200) + 6 * direct_v - direct_e // 2
    )
    assert 916896 * mass < (650000 * a + 3648 * n) * count
    assert 916744 * mass < (650000 * a + 3644 * n) * count
    assert 916460 * mass < (650000 * a + 3635 * n) * count
    return count, check_moves(g, residual)


def irregular():
    """Six copies of K(22,34) exercise the nonzero excess terms directly."""
    l, r, copies = 22, 34, 6
    n, a = copies * (l + r), copies * r
    m = copies * Q(l*2**(l-1) + r*2**(r-1), 2**l + 2**r - 1)
    assert n > 309 and r > 32 and 20 * copies * l * r <= 271 * n
    assert 916896 * m < 650000 * a + 3648 * n + 123 * copies * l * (r - 29)
    assert 916744 * m < 650000 * a + 3644 * n + 121 * copies * l * (r - 30)
    assert 916460 * m < 650000 * a + 3635 * n + 118 * copies * l * (r - 32)
    assert 4 * m < 3 * a
    print("Irregular example, order", n, "average degree", Q(2*copies*l*r, n))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    weights = verify_constants()
    check_order()
    sets = total = moves = 0
    for n, expected in enumerate([1, 2, 7, 41, 388, 5789], 1):
        cnt = 0
        for g in graphs(n):
            cnt += 1
            count, marked = check(g, weights)
            sets += count
            moves += marked
        assert cnt == expected, (n, cnt)
        total += cnt
    print("Verified", total, "labelled triangle-free graphs,", sets, "independent sets.")
    print("Checked", moves, "marked insertions through order six.")
    irregular()
    # The 4-regular circulant on 13 vertices attains the edge bound.
    g = [sum(1 << ((i + j) % 13) for j in (-5, -1, 1, 5)) for i in range(13)]
    count, marked = check(g, weights, tight=True)
    print("Edge equality at order 13,", count, "independent sets,", marked, "insertions.")
