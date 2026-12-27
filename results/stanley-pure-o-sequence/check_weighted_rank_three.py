"""Check all local restrictions in the weighted rank-three construction.

Use 1,2,3 for the ordered basis with lengths a1 <= a2 <= a3.
A side is a set of labels and stands for the sum of their lengths.
No floating point arithmetic or optional packages.
"""

from collections import Counter
from itertools import combinations, product
from math import comb


B = frozenset((1, 2, 3))
PRIORITY = {B - {3}: 0, B: 1, B - {1}: 2, B - {2}: 3}


def require(ok, *data):
    if not ok:
        raise AssertionError(data)


def subsets(s):
    s = sorted(s)
    for k in range(len(s) + 1):
        yield from map(frozenset, combinations(s, k))


def labels(i):
    return frozenset((i,))


def bounded(u, v):
    # Necessary and sufficient for sum(a[i] for i in u) <= sum(a[i] for i in v)
    # on the whole ordered nonnegative cone. Test each suffix indicator ray.
    return all(sum(i >= k for i in u) <= sum(i >= k for i in v) for k in B)


def subset_minimum(u, v):
    require(u <= v or v <= u, u, v)
    return u & v


def tower_lines(n):
    """All simple rank-three geometries on 1..n in which 1,2,3 form a basis."""
    candidates = [s for s in subsets(range(1, n + 1)) if len(s) >= 3 and not B <= s]

    def extend(chosen, start):
        yield tuple(chosen)
        for j in range(start, len(candidates)):
            line = candidates[j]
            if all(len(previous & line) < 2 for previous in chosen):
                yield from extend(chosen + [line], j + 1)

    return extend([], 0)


def oracle(lines, point):
    def independent(s):
        flat_points = frozenset(point[e] for e in s)
        if len(flat_points) < len(s) or len(s) > 3:
            return False
        return len(s) < 3 or not any(flat_points <= line for line in lines)
    return independent


def pair(e, f, support, meet):
    """Corners of the pair fibre, indexed by the outside variables."""
    a, b = support[e], support[f]
    if len(b) < len(a):
        return pair(f, e, support, meet)
    if len(a) == 1:
        return [{e: a, f: (meet if len(meet) == 2 else B) - a}]
    if a == b and len(a) == 2:
        u, v = sorted(a)
        x, y = sorted((e, f))
        return [{x: labels(u), y: labels(v)}]
    if len(a) == len(b) == 3:
        x, y = sorted((e, f))
        if meet:
            if meet == {3}:
                return [{x: B - meet, y: meet}]
            return [{x: meet, y: B - meet}]
        return [{x: labels(2), y: B - {2}}, {x: B - {3}, y: labels(3)}]
    if meet:
        require(a == B - meet and b == B, a, b, meet)
        return [{e: a, f: meet}]
    # Different two-element supports, or one two-element support and B.
    u = a - b if len(b) == 2 else labels(max(a))
    v = b - a
    return [{e: u, f: B - u}, {e: B - v, f: v}]


def triple(s, support, meets):
    """Choose one assignment for a triple by the priority and parallel rules."""
    def order(e):
        return PRIORITY[support[e]], e

    singletons = [e for e in s if len(support[e]) == 1]
    fixed = {e: support[e] for e in singletons}
    others = sorted(s - set(singletons), key=order)
    if len(singletons) >= 2:
        if others:
            fixed[others[0]] = B - frozenset().union(*fixed.values())
        return fixed
    if singletons:
        e, = singletons
        i, = support[e]
        f, g = others
        for x in others:
            if len(support[x]) == 2 and i in support[x]:
                fixed[x] = support[x] - {i}
        if len(fixed) >= 2:
            for x in others:
                if x not in fixed:
                    fixed[x] = B - frozenset().union(*fixed.values())
            return fixed
        # The two remaining elements have support B or B-{i}.
        if support[f] == support[g] == B:
            line = meets[frozenset((f, g))]
            if line:
                v, = line
                x = g if v == 3 else f
                fixed[x] = line
                fixed[g if x == f else f] = B - {i, v}
                return fixed
        if support[f] != support[g]:
            if support[g] == B:
                f, g = g, f
            # g is the two-element support. Give it the larger length.
        u, v = sorted(B - {i})
        fixed[f], fixed[g] = labels(u), labels(v)
        return fixed

    for edge in subsets(s):
        if len(edge) == 2 and len(meets[edge]) == 2:
            e, f = sorted(edge, key=order)
            g, = s - edge
            i, j = sorted(meets[edge])
            return {e: labels(i), f: labels(j), g: B - meets[edge]}
    x, y, z = others
    pinned = [min(edge, key=order) for edge in subsets(s)
              if len(edge) == 2 and 1 in meets[edge]]
    require(len(pinned) <= 1, s, pinned)
    if pinned and pinned[0] == y:
        x, y = y, x
    return {x: labels(1), y: labels(2), z: labels(3)}


def fibres(outside, independent):
    js = [s for s in subsets(outside) if independent(s)]
    support = {e: frozenset(i for i in B if independent((B - {i}) | {e}))
               for e in outside}
    meets = {s: frozenset(i for i in B if not independent(s | {i}))
             for s in js if len(s) == 2}
    boxes = {frozenset(): [{}]}
    for s in js[1:]:
        if len(s) == 1:
            e, = s
            boxes[s] = [{e: support[e]}]
        elif len(s) == 2:
            boxes[s] = pair(*sorted(s), support, meets[s])
        else:
            boxes[s] = [triple(s, support, meets)]
    return boxes


def count_by_support(s, independent):
    """Sum y^I times the product of 1-y_i over basis points outside I."""
    result = Counter()
    for i in subsets(B):
        if independent(i | s):
            for j in subsets(B - i):
                result[i | j] += (-1) ** len(j)
    return {k: v for k, v in result.items() if v}


def count_by_boxes(s, corners):
    result = Counter()
    for chosen in subsets(range(len(corners))):
        if not chosen:
            continue
        sides = dict(corners[min(chosen)])
        for j in chosen:
            for e in s:
                sides[e] = subset_minimum(sides[e], corners[j][e])
        for t in subsets(s):
            union = frozenset().union(*(sides[e] for e in t))
            require(len(union) == sum(len(sides[e]) for e in t), sides, t)
            result[union] += (-1) ** (len(chosen) + len(t) + 1)
    return {k: v for k, v in result.items() if v}


def check_local(s, independent):
    boxes = fibres(s, independent)
    for j, rows in boxes.items():
        require(count_by_support(j, independent) == count_by_boxes(j, rows), j, rows)
        active = frozenset(i for i in B if any(independent((B - {i}) | {e}) for e in j))
        for row in rows:
            require(set(row) == j and all(row.values()), j, row)
            require(frozenset().union(*row.values()) == active, j, row, active)
            require(sum(map(len, row.values())) == len(active), j, row)
        for e in j:
            child = j - {e}
            for row in rows:
                require(any(all(bounded(row[x], target[x]) for x in child)
                            for target in boxes[child]), "projection", j, row, boxes[child])
            # If the added point uses a previously absent basis label, every
            # smaller corner extends. The written argument only needs this case.
            old = frozenset().union(*(boxes[frozenset((x,))][0][x] for x in child))
            if old < active:
                for row in boxes[child]:
                    require(any(all(bounded(row[x], target[x]) for x in child)
                                for target in rows), "extension", child, row, rows)


def exhaustive():
    counts = Counter()
    for new in range(4):
        new_points = frozenset(range(4, 4 + new))
        for lines in tower_lines(3 + new):
            for singles in subsets(B):
                if new + len(singles) > 3:
                    continue
                point = {e: e for e in B | new_points}
                point.update({10 + i: i for i in singles})
                s = frozenset(point) - B
                independent = oracle(lines, point)
                if independent(s):
                    check_local(s, independent)
                    counts[len(s)] += 1
    return dict(sorted(counts.items()))


def expanded_check(lines, core, weights):
    """Compare all independent sets of the expanded matroid with the ideal."""
    outside = frozenset(core) - B
    independent = oracle(lines, core)
    rank = sum(weights.values()) - len(outside)
    copies = [e for e, w in weights.items() for _ in range(w)]
    expected = Counter()
    for chosen in subsets(range(len(copies))):
        full = frozenset(core) - {e for j, e in enumerate(copies) if j not in chosen}
        if independent(full):
            k = len(chosen)
            for l in range(rank - k + 1):
                expected[k + l] += (-1) ** l * comb(rank - k, l)
    ideal = set()
    for s, boxes in fibres(outside, independent).items():
        for row in boxes:
            ranges = [range(weights[e], weights[e] + sum(weights[i] for i in row[e]))
                      if e in s else range(weights[e]) for e in sorted(outside)]
            ideal.update(product(*ranges))
    require(Counter(map(sum, ideal)) == expected, "counts", weights)
    for x in ideal:
        raised = False
        for j, power in enumerate(x):
            if power:
                require(x[:j] + (power - 1,) + x[j + 1:] in ideal, "divisor", x, j)
            if x[:j] + (power + 1,) + x[j + 1:] in ideal:
                raised = True
        require(raised or sum(x) == rank, "purity", x, rank)
    return len(ideal)


def examples():
    # Fano plane, one parallel point, and a point on no old line.
    lines = tuple(map(frozenset, [(1, 2, 4), (1, 3, 5), (2, 3, 6), (1, 6, 7),
                                  (2, 5, 7), (3, 4, 7), (4, 5, 6)]))
    core = {i: i for i in range(1, 9)}
    core[9] = 3
    for w in ((1, 1, 1, 1, 1, 1, 1, 1, 1), (1, 2, 4, 1, 1, 1, 1, 2, 1),
              (2, 2, 3, 1, 1, 2, 1, 1, 1)):
        yield expanded_check(lines, core, dict(enumerate(w, 1)))


if __name__ == "__main__":
    print("Local configurations by outside size:", exhaustive())
    print("Monomial counts in full examples:", list(examples()))
