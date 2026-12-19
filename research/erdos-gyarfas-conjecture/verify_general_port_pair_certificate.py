#!/usr/bin/env python3
"""Audit the exact simple-path multiplicity and hexagon correction."""
from collections import Counter
from itertools import combinations
from random import Random

from verify_forced_word_and_layered_shores import word
from verify_linear_port_budget import lengths


def paths_from(g, a, bound):
    def dfs(path, seen):
        if len(path) == bound + 1:
            yield tuple(path)
            return
        for v in g[path[-1]] - seen:
            yield from dfs(path + [v], seen | {v})
    return dfs([a], {a})


def tally(g, color, S):
    part = set(range(color, len(g), 2))
    opposite = set(range(1-color, len(g), 2))
    pairs = Counter((a, p[-1]) for a in S for p in paths_from(g, a, 4)
                    if p[-1] in S and p[-1] > a)
    assert all(n in (1, 2) for n in pairs.values())
    hexagons = [p for a in range(len(g)) for p in paths_from(g, a, 5)
                if min(p) == a and p[-1] in g[a] and p[1] < p[-1]]
    eta = Counter()
    for p in hexagons:
        for i, x in enumerate(p):
            b = p[(i+3) % len(p)]
            if x not in opposite or b not in S:
                continue
            for a in (g[x] & S) - set(p):
                eta[tuple(sorted((a, b)))] += 1
    assert eta == Counter({pair: 1 for pair, n in pairs.items() if n == 2})
    group_counts, group_paths = [], 0
    for v in part:
        groups = [g[l] & (S - {v}) for l in g[v]]
        assert all(not x & y for x, y in combinations(groups, 2))
        group_counts.append(sum(bool(x) for x in groups))
        group_paths += sum(len(x)*len(y) for x, y in combinations(groups, 2))
    assert group_paths == sum(pairs.values())
    h = sum(len(g[l]) == 3 and len(g[l] & S) in (1, 2) for l in opposite)
    j = sum(f in (0, 3) for f in group_counts)
    assert sum(group_counts) == 2*len(S)+h
    assert len(part) >= 2*len(S) + h + j - len(pairs) - sum(eta.values())
    return pairs, (len(part), h, j, sum(eta.values()))


def chord_fixture(n, rng):
    g = [{(i+1) % (2*n), (i-1) % (2*n)} for i in range(2*n)]
    for _ in range(13):
        a, b = 2*rng.randrange(n), 2*rng.randrange(n)+1
        if b not in g[a] and len(g[a]) == len(g[b]) == 2 and not lengths(g, a, b, {3, 7, 15}):
            g[a].add(b)
            g[b].add(a)
    return g


def main():
    rng = Random(64)
    cases = double = 0
    for j in range(165):
        g = chord_fixture(rng.randrange(5, 12), rng)
        for color in (0, 1):
            avail = [v for v in range(color, len(g), 2) if len(g[v]) == 2]
            for _ in range(12):
                ports = set(rng.sample(avail, rng.randrange(min(6, len(avail))+1)))
                p, (_, _, _, eta) = tally(g, color, ports)
                double += eta
                cases += 1

    seams = multi = 0
    for j in range(180):
        a = word(4)
        z = chord_fixture(rng.choice((5, 6, 7, 9, 10)), rng)
        u = [v for v in range(1, len(a), 2) for _ in range(3-len(a[v]))]
        v = [x for x in range(0, len(z), 2) if len(z[x]) == 2]
        k = rng.randrange(1, min(5, len(v), len(u))+1) if v else 0
        chosen = list(zip(rng.sample(u, k), rng.sample(v, k)))
        assert all(lengths(a, x, y, {14}) for x, y in combinations(sorted({p for p,q in chosen}), 2))
        offset = len(a)
        combined = [s.copy() for s in a] + [{v+offset for v in s} for s in z]
        for l, r in chosen:
            if lengths(combined, l, r+offset, {3, 7, 15}):
                break
            combined[l].add(r+offset)
            combined[r+offset].add(l)
        else:
            assignment = {r: l for l, r in chosen}
            p, (t, h, j, eta) = tally(z, 0, set(assignment))
            C = sum(assignment[x] == assignment[y] or not lengths(a, assignment[x], assignment[y], {10})
                    for x, y in combinations(assignment, 2))
            assert len(p) <= C and t >= 2*k + h + j - C - eta
            seams += 1
            multi += int(k >= 2)
    # Explicit joins for a repeated outlet (C=1) and a three-outlet clique (C=0).
    a = word(4)
    for zsize, chosen, expected_c, expected_p in [
        (20, [(len(a)-1, 0), (len(a)-1, 4)], 1, 1),
        (48, [(5, 0), (11, 16), (17, 32)], 0, 0),
    ]:
        z = [{(i+1) % zsize, (i-1) % zsize} for i in range(zsize)]
        offset = len(a)
        combined = [s.copy() for s in a] + [{v+offset for v in s} for s in z]
        for l, r in chosen:
            assert not lengths(combined, l, r+offset, {3, 7, 15})
            combined[l].add(r+offset)
            combined[r+offset].add(l)
        assignment = {r: l for l, r in chosen}
        p, (t, h, j, eta) = tally(z, 0, set(assignment))
        C = sum(assignment[x] == assignment[y] or not lengths(a, assignment[x], assignment[y], {10})
                for x, y in combinations(assignment, 2))
        assert (C, len(p)) == (expected_c, expected_p)
        assert t >= 2*len(chosen) + h + j - C - eta
        seams += 1
        multi += 1
    assert cases and double and seams and multi
    print(f"{cases} port selections, {double} hexagon-corrected double pairs; "
          f"{seams} allowed physical joins ({multi} with ≥2 seams)")


if __name__ == "__main__":
    main()
