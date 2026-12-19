"""Exact finite checks for the long-progression counts. Python 3.12 or later."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd
from random import Random


def height(d, e):
    return max(d, e) // gcd(d, e)


def square_sum(counts):
    return sum(value * value for value in counts.values())


def short_counts(rows, chosen, statistics):
    """Expand the short-multiple and translated coincidence counts directly."""
    steps = list(rows)
    length = len(rows[steps[0]])
    M = len(steps)
    K = len(chosen[steps[0]])
    incidences = Counter(x for d in steps for x in chosen[d])
    n = len(incidences)
    X = [x for x, b in incidences.items() if 4 * n * b >= M * K]
    m = len(X)
    popular = {d: set(rows[d]).intersection(X) for d in steps}
    assert sum(incidences[x] for x in X) * 4 >= 3 * M * K
    assert 2 * sum(2 * len(set(chosen[d]).intersection(X)) >= K for d in steps) >= M

    r = Counter(d * h for d in steps for h in range(1 - 2 * length, 2 * length) if h)
    H = {(d, e): Fraction(1, height(d, e)) for d, e in product(steps, repeat=2)}
    assert max(r.values()) <= 4 * length
    assert square_sum(r) <= 4 * length * sum(H.values())

    g = {d: Counter(x - y for x in popular[d] for y in X) for d in steps}
    q = {d: square_sum(g[d]) for d in steps}
    # Pairs of rows sharing an ordered pair of offsets.
    mu = {d: Counter((x - y, z - y) for x, z in permutations(popular[d], 2) for y in X)
          for d in steps}
    mu_all = Counter()
    for counts in mu.values():
        mu_all.update(counts)
    Q = square_sum(mu_all)
    expanded = 0
    for d, e in product(steps, repeat=2):
        cross = sum(c * mu[e][uv] for uv, c in mu[d].items())
        dot = sum(c * g[e][u] for u, c in g[d].items())
        assert cross <= 4 * length * H[d, e] * dot
        assert dot * dot <= q[d] * q[e]
        expanded += cross
    assert expanded == Q
    E1 = sum(r[x - y] for x in X for y in X)
    assert sum(q.values()) <= length * (M * m + E1)
    statistics["row pairs"] += M * M

    def energy(a, b):
        # E_{a/b}, with no truncation of nonintegral offsets.
        R = {t * b: c for t, c in r.items()}

        def at(z):
            return R.get(a * z, 0)

        E = sum(at(x - y) for x in X for y in X)
        N = [sum(at(x - y) for x in popular[d]) for d in steps for y in X]
        T = sum(N)
        S = sum(u * u for u in N)
        assert T * 4 * n >= M * K * E
        assert T * T <= M * m * S
        off = sum(c * at(u) * at(v) for (u, v), c in mu_all.items())
        diag = sum(at(x - y) ** 2 for d in steps for x in popular[d] for y in X)
        assert diag + off == S and diag <= 4 * length * T
        assert off * off <= square_sum(r) ** 2 * Q
        statistics["energy expansions"] += 1
        return E

    for a, b in [(2, 1), (1, 2), (-1, 1), (3, 2), (-2, 3)]:
        # lambda = a/b. All translated values are multiplied by b.
        bX = {b * z for z in X}
        relations = sum(incidences[x] for x in X for y in X
                        if ((b - a) * x + a * y) in bX)
        coincidence = F2 = V2 = 0
        for d in steps:
            delta = (b - a) * d
            F = Counter(b * c + j * delta for c in X for j in range(length))
            V = Counter(a * y + (b - a) * rows[d][0] + t * delta
                        for y in X for t in range(2 * length))
            coincidence += sum(u * V[z] for z, u in F.items())
            F2 += square_sum(F)
            V2 += square_sum(V)
        assert length * relations <= coincidence
        assert coincidence ** 2 <= F2 * V2
        assert F2 <= length * (M * m + energy(b, b - a))
        assert V2 <= 2 * length * (M * m + energy(a, b - a))
        statistics["shifted counts"] += 1


def check_labels(rows, selected_indices, statistics):
    """Keep the two integer labels. Compute all weight denominators via set intersection."""
    M = len(rows)
    K = len(next(iter(selected_indices.values())))
    length = len(next(iter(rows.values())))
    chosen = {d: [rows[d][i] for i in indices] for d, indices in selected_indices.items()}
    inc = Counter(x for row in chosen.values() for x in row)
    X = {x for x in inc if 4 * len(inc) * inc[x] >= M * K}
    keep = {d: [i for i in indices if rows[d][i] in X]
            for d, indices in selected_indices.items()}
    keep = {d: indices for d, indices in keep.items() if 2 * len(indices) >= K}
    assert 2 * len(keep) >= M
    multipliers = range((K + 15) // 16, K // 8 + 1)
    assert 32 * len(multipliers) >= K
    by_step = defaultdict(dict)
    for d in keep:
        for t in multipliers:
            by_step[t * d][d] = t
    supports = {d: set(rows[d]) for d in keep}
    pair_weights = Counter()
    encounter = Counter()
    W = total = 0
    for s, group in by_step.items():
        for d, t in group.items():
            classes = defaultdict(list)
            for i in keep[d]:
                classes[i % t].append(i)
            for e, u in group.items():
                if e == d:
                    continue
                hits = sum(any(rows[d][i] in supports[e] for i in J) for J in classes.values())
                assert hits <= gcd(t, u)
                encounter[d, e] += hits
            large = 0
            for J in classes.values():
                points = {rows[d][i] for i in J}
                w = sum(bool(points & supports[e]) for e in group)
                W += w
                if len(J) < 3:
                    continue
                large += len(J)
                weight = Fraction(1, w)
                for i, k in permutations(J, 2):
                    third = next(z for z in J if z != i and z != k)
                    h, j = (k - i) // t, (third - i) // t
                    a, b, c = rows[d][i], rows[d][k], rows[d][third]
                    assert j and h and j != h and K * max(abs(h), abs(j)) <= 16 * length
                    assert b - a == h * s and h * (c - a) == j * (b - a)
                    pair_weights[a, b, h, j] += weight
            assert 4 * large >= K
            total += large
    for (d, e), hits in encounter.items():
        assert hits * height(d, e) ** 2 <= K ** 2
    assert W <= sum(Fraction(K ** 2, height(d, e) ** 2) for d, e in product(rows, repeat=2))
    assert max(pair_weights.values()) <= 1
    assert 3 * W * sum(pair_weights.values()) >= 2 * total ** 2
    statistics["labeled pairs"] += len(pair_weights)
    statistics["weighted families"] += 1


def main():
    stats = Counter()
    rng = Random(1381)
    for steps in combinations([1, 2, 3, 4, 6, 9], 3):
        for length in (4, 6, 8):
            for offset in (0, 1, 10**25):
                starts = {d: offset * rng.randrange(-2, 3) - d * (length // 2) for d in steps}
                rows = {d: [starts[d] + i * d for i in range(length)] for d in steps}
                chosen = {d: rng.sample(row, length - (offset % 3)) for d, row in rows.items()}
                short_counts(rows, chosen, stats)
    for K, length in [(64, 64), (65, 120), (80, 83), (96, 100)]:
        for shift in (0, 1, 10**25):
            steps = [3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 18, 20]
            starts = {d: shift * rng.randrange(-2, 3) - d * (length // 2) for d in steps}
            rows = {d: [starts[d] + i * d for i in range(length)] for d in steps}
            indices = {d: sorted(rng.sample(range(length), K)) for d in steps}
            check_labels(rows, indices, stats)
    for name, value in sorted(stats.items()):
        print(f"{name}: {value:,}")


if __name__ == "__main__":
    main()
