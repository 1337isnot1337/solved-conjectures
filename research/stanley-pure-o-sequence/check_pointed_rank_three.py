"""Local and full checks for simultaneous two-sums on rank-three hosts."""

from collections import Counter
from itertools import product
from math import comb

from check_weighted_rank_three import B, count_by_support, oracle, require, subsets, tower_lines


def missing(support):
    i, = B - support
    return i


def pair(edge, s, line, a, rich):
    e, f = sorted(edge, key=lambda x: (len(s[x]), x))
    total = sum(a.values())
    if len(s[e]) == 1:
        i, = s[e]
        other = (line if len(line) == 2 else B) - {i}
        return [{e: a[i], f: sum(a[j] for j in other)}]
    if s[e] == s[f] == B:
        if line:
            j, = line
            lo, hi = sorted((a[j], total - a[j]))
            return [{e: lo, f: hi}]
        low, mid, high = sorted(a.values())
        return [{e: mid, f: low + high}, {e: low + mid, f: high}]
    if len(s[f]) == 2 and missing(s[f]) < missing(s[e]):
        e, f = f, e
    i = missing(s[e])
    low, high = sorted(a[j] for j in s[e])
    if s[e] == s[f]:
        return [{e: low, f: high}]
    if line:
        require(s[f] == B and line == {i}, edge, line)
        return [{e: low + high, f: a[i]}]
    first = high if rich else a[missing(s[f])]
    return [{e: first, f: total - first}, {e: low + high, f: a[i]}]


def triple(edge, s, lines, a, rich):
    small = sorted(x for x in edge if len(s[x]) == 1)
    two = sorted((x for x in edge if len(s[x]) == 2), key=lambda x: (missing(s[x]), x))
    full = sorted(x for x in edge if len(s[x]) == 3)
    result = {x: a[next(iter(s[x]))] for x in small}
    if len(small) >= 2:
        for x in two + full:
            result[x] = sum(a.values()) - sum(result.values())
        return result
    if small:
        e, = small
        i, = s[e]
        lo, hi = sorted(a[k] for k in B - {i})
        if len(full) == 2 or (len(two) == 2 and s[two[0]] == s[two[1]]):
            f, g = two + full
            return {**result, f: lo, g: hi}
        if full:
            f, = two
            g, = full
            j = missing(s[f])
            if i == j:
                return {**result, f: hi, g: lo}
            return {**result, f: a[missing({i, j})], g: a[j]}
        f, g = two
        if rich and s[f] == B - {i}:
            return {**result, f: hi, g: lo}
        for x in two:
            if i in s[x]:
                result[x] = a[next(iter(s[x] - {i}))]
        for x in two:
            if x not in result:
                result[x] = sum(a.values()) - sum(result.values())
        return result

    if len(full) == 3:
        e, f, g = full
        low, mid, high = sorted(a.values())
        if any(a[i] == low for i in lines[frozenset((f, g))]):
            low, mid = mid, low
        return {e: low, f: mid, g: high}
    e = two[0]
    i = missing(s[e])
    lo, hi = sorted(a[j] for j in s[e])
    if len(full) == 2:
        f, g = full
        p, q = sorted((a[i], lo))
        if i in lines[frozenset((e, g))]:
            p, q = lo, a[i]
        return {e: hi, f: p, g: q}
    f, g = (two + full)[1:]
    if s[e] == s[f]:
        return {e: lo, f: hi, g: a[i]}
    if s[f] == s[g] and not rich:
        j = missing(s[f])
        u, v = sorted(a[k] for k in s[f])
        return {e: a[j], f: u, g: v}
    if not rich:
        return {e: a[missing(s[f])], f: a[missing(s[g])], g: a[i]}
    p, q = sorted((a[i], lo))
    if s[f] == s[g]:
        return {e: hi, f: p, g: q}
    return {e: hi, f: q, g: p}


def data(outside, independent):
    js = [j for j in subsets(outside) if independent(j)]
    support = {e: frozenset(i for i in B if independent((B - {i}) | {e})) for e in outside}
    lines = {j: frozenset(i for i in B if not independent(j | {i})) for j in js if len(j) == 2}
    return js, support, lines


def rows(j, support, lines, a, rich):
    if not j:
        return [{}]
    if len(j) == 1:
        e, = j
        return [{e: sum(a[i] for i in support[e])}]
    if len(j) == 2:
        return pair(j, support, lines[j], a, rich)
    return [triple(j, support, lines, a, rich)]


def box_num(j, corners):
    out = Counter()
    for chosen in subsets(range(len(corners))):
        if chosen:
            sides = {e: min(corners[r][e] for r in chosen) for e in j}
            for t in subsets(j):
                out[sum(sides[e] for e in t)] += (-1) ** (1 + len(chosen) + len(t))
    return {k: v for k, v in out.items() if v}


def inside(row, target, subset):
    return all(row[x] <= target[x] for x in subset)


def check_local(j, independent, rich):
    js, s, lines = data(j, independent)
    coeffs = count_by_support(j, independent)
    union = frozenset().union(*s.values())
    old = {e: j - {e} for e in j}
    old_supports = {e: frozenset().union(*(s[x] for x in child)) for e, child in old.items()}
    checked = {}
    for vector in product(range(4), repeat=3):
        a = dict(enumerate(vector, 1))
        targets = rows(j, s, lines, a, rich)
        expected = Counter()
        for v, mult in coeffs.items():
            expected[sum(a[i] for i in v)] += mult
        require(box_num(j, targets) == {k: v for k, v in expected.items() if v}, vector, j, targets)
        for row in targets:
            require(sum(row.values()) == sum(a[i] for i in union), j, row, vector)
        for e, child in old.items():
            prior = rows(child, s, lines, a, rich)
            for row in targets:
                require(any(inside(row, x, child) for x in prior),
                        "projection", rich, vector, j, s, lines, row, child, prior)
            added = union - old_supports[e]
            if (not rich or s[e] == B) and any(a[i] for i in added):
                for row in prior:
                    require(any(x[e] > 0 and inside(row, x, child) for x in targets),
                            "extension", rich, vector, j, row, targets, e)
        for i in range(3):
            if vector[i]:
                before = vector[:i] + (vector[i] - 1,) + vector[i + 1:]
                for u, v in zip(checked[before], targets, strict=True):
                    require(inside(u, v, j), "monotonicity", rich, j, vector, u, v)
        checked[vector] = targets


def local():
    counts = Counter()
    for new in range(4):
        extra = frozenset(range(4, 4 + new))
        for lines in tower_lines(3 + new):
            for singles in subsets(B):
                if new + len(singles) > 3:
                    continue
                point = {e: e for e in B | extra}
                point.update({10 + i: i for i in singles})
                j = frozenset(point) - B
                independent = oracle(lines, point)
                if independent(j):
                    for rich in (True, False):
                        if rich or B not in data(j, independent)[1].values():
                            check_local(j, independent, rich)
                            counts[rich] += 1
    return dict(counts)


def uniform_piece_example(lines, points, ranks, coranks):
    """Replace each element by U_{s,s+k} along an ordinary port."""
    ground = sorted(points)
    outside = frozenset(ground) - B
    independent = oracle(lines, points)
    js, support, meets = data(outside, independent)
    rich = B in support.values()
    d = 3 + sum(s - 1 for s in ranks)
    expected = Counter()
    sizes = [s + k - 1 for s, k in zip(ranks, coranks, strict=True)]
    # Directly count subsets shore by shore, grouped only by their cardinalities.
    for u in product(*(range(s + 1) for s in ranks)):
        full = frozenset(e for e in ground if u[e - 1] == ranks[e - 1])
        if independent(full):
            choices = 1
            for n, j in zip(sizes, u, strict=True):
                choices *= comb(n, j)
            for b in range(d - sum(u) + 1):
                expected[sum(u) + b] += choices * (-1) ** b * comb(d - sum(u), b)
    expected = {i: v for i, v in expected.items() if v}
    ideal = set()
    choices = [[u for u in product(range(s + 1), repeat=k - 1) if sum(u) <= s]
               for s, k in zip(ranks, coranks, strict=True)]
    for base in product(*choices):
        w = {e: ranks[e - 1] - sum(base[e - 1]) for e in ground}
        a = {i: w[i] for i in B}
        unmarked = sum(base, ())
        for j in js:
            for row in rows(j, support, meets, a, rich):
                offsets = [range(w[e], w[e] + row[e]) if e in j else range(w[e])
                           for e in sorted(outside)]
                ideal.update(unmarked + x for x in product(*offsets))
    require(dict(Counter(map(sum, ideal))) == expected, "counts", expected, len(ideal))
    for u in ideal:
        top = True
        for i, value in enumerate(u):
            if value:
                require(u[:i] + (value - 1,) + u[i + 1:] in ideal, "down", u, i)
            if u[:i] + (value + 1,) + u[i + 1:] in ideal:
                top = False
        require(not top or sum(u) == d, "maximal", u, d)
    return len(ideal)


def examples():
    fano = tuple(map(frozenset, [(1, 2, 4), (1, 3, 5), (2, 3, 6), (1, 6, 7),
                                (2, 5, 7), (3, 4, 7), (4, 5, 6)]))
    points = {i: i for i in range(1, 9)}
    points[9] = 3
    yield uniform_piece_example(fano, points, (2, 1, 2, 1, 1, 1, 1, 1, 2),
                                (2, 2, 2, 1, 1, 2, 1, 2, 1))
    # Two points on each basis line, no point with full support.
    trisides = tuple(map(frozenset, [(1, 2, 4, 5), (1, 3, 6, 7), (2, 3, 8, 9)]))
    yield uniform_piece_example(trisides, {i: i for i in range(1, 10)},
                                (1, 2, 2, 1, 1, 1, 2, 1, 1), (2, 2, 2, 1, 2, 1, 1, 1, 2))


if __name__ == "__main__":
    print("Configurations with and without full support available:", local())
    print("Two-sum example sizes:", list(examples()))
