#!/usr/bin/env python3
"""Finite checks for the written Erdős–Sauer multiplicity bounds."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from random import Random


def bits(x):
    while x:
        v = x & -x
        yield v
        x -= v


def faces(x):
    return tuple(x ^ v for v in bits(x))


def number(points):
    return sum(1 << i for i in points)


def touch(x, y):
    return (x & y).bit_count() >= 3


def check_simultaneous():
    """Normalize T, and test all two-choice lists in rank four.

    Larger lists can be restricted arbitrarily to two choices.
    Fresh replacement points are labeled by order of first use.
    """
    counts = Counter()
    for u in range(2, 5):
        ground = 15
        roots = [(ground ^ (1 << i)) | (16 << i) for i in range(u)]

        def extend(lists, outside, fresh):
            i = len(lists)
            if i == u:
                assert any(all(not touch(a, b) for a, b in combinations(selection, 2))
                           for selection in product(*lists))
                counts[u] += 1
                if any(outside[i] == j and outside[j] == i
                       for i, j in combinations(range(u), 2)):
                    counts['crossovers'] += 1
                return
            for v in range(u + fresh + 1):
                if v == i:
                    continue
                for a, b in combinations(bits(roots[i] & ground), 2):
                    trial = [(roots[i] ^ omit) | (16 << v) for omit in (a, b)]
                    assert all(not touch(ground, x) for x in trial)
                    if any(touch(x, r) for x in trial for j, r in enumerate(roots) if j != i):
                        continue
                    extend(lists + [trial], outside + [v], fresh + (v == u + fresh))

        extend([], [], 0)
    assert counts['crossovers'] > 0
    print("simultaneous choices", dict(counts))


def check_parameters():
    def lower_log(x):
        assert x > 1

        def part(y):
            z = (y - 1) / (y + 1)
            return 2 * sum(z**j / j for j in range(1, 16, 2))

        shifts = 0
        while x >= 2:
            x /= 2
            shifts += 1
        return shifts * part(Fraction(2)) + part(x)

    for k, d, t in [(1000, 1400, 6), (10000, 22000, 9), (10**6, 4*10**6, 13)]:
        b = 1 + (k - 4) * (k - 5) // 2
        assert lower_log(Fraction(b, 1 + t*(d+k-1))) > Fraction(t*k*(d-1), (t-1)*b)
    for k in range(4, 401):
        a = (k - 1) // 2
        for i in range(k+1):
            s = 0 if i <= 1 else (k - 2)//2 if i == 2 else a
            assert max(1, i) * a <= a + (k-1)*s
            assert k-1 <= 3*a
    print("finite inequalities passed")


def add_edge(graph, a, b):
    assert a != b
    graph[a].add(b)
    graph[b].add(a)


def color(graph, groups, totals):
    """Break complete four-vertex components and find a proper coloring."""
    graph = [set(s) for s in graph]
    assert all(len(s) <= 2 for s in graph)
    extra = []
    for group in groups:
        a, b, c = group[:3]
        if b not in graph[a]:
            extra.append((a, b, c))
        add_edge(graph, a, b)
    for a, b, c in extra:
        if len(graph[a]) == 3 and all(y in graph[x] for x, y in combinations(graph[a], 2)):
            assert c not in graph[a]
            graph[a].remove(b)
            graph[b].remove(a)
            add_edge(graph, a, c)
            totals['complete component repairs'] += 1
    assert all(len(s) <= 3 for s in graph)
    assignment = {}

    def search():
        if len(assignment) == len(graph):
            return True
        v = max((i for i in range(len(graph)) if i not in assignment),
                key=lambda i: (sum(j in assignment for j in graph[i]), len(graph[i])))
        for value in range(3):
            if all(assignment.get(j) != value for j in graph[v]):
                assignment[v] = value
                if search():
                    return True
                del assignment[v]
        return False

    assert search()
    assert all(len({assignment[i] for i in group}) >= 2 for group in groups)
    return assignment


def pair_records(items):
    if len(items) < 3:
        return []
    assert len(items) <= 4 and max(Counter(items).values()) <= 2
    for i in range(1, len(items)):
        rest = items[1:i] + items[i+1:]
        if items[0] != items[i] and len(set(rest)) == len(rest):
            return [(items[0], items[i])] + ([tuple(rest)] if len(rest) == 2 else [])
    raise AssertionError(items)


def maximum(family):
    """Branch on whether a vertex of the conflict graph is used."""
    mask = [sum(1 << j for j, b in enumerate(family) if touch(a, b)) for a in family]

    @lru_cache(None)
    def best(s):
        if not s:
            return ()
        i = (s & -s).bit_length() - 1
        return max((family[i],) + best(s & ~mask[i]), best(s ^ (1 << i)), key=len)

    return best((1 << len(family))-1)


def check_family(family, roots, totals):
    owner = {f: r for r in roots for f in faces(r)}
    assert len(owner) == 4 * len(roots)
    degrees = Counter(f for x in family for f in faces(x))
    assert all(degrees[f] <= 3 for f in owner)
    marked = defaultdict(set)
    private = defaultdict(list)
    multi = []
    for x in family:
        if x in roots:
            continue
        links = [f for f in faces(x) if f in owner]
        assert len(links)
        if len(links) == 1:
            f = links[0]
            marked[owner[f]].add(f)
            private[f].append(x)
        else:
            multi.append(links)

    # A separate check of the whole-top cover on the same inputs.
    whole = set()
    budget = 0
    graph = []
    var = {}
    groups = []
    fixed = set()
    for r in roots:
        d = len(marked[r])
        totals['marked ' + str(d)] += 1
        if d < 2:
            whole.update(faces(r))
            budget += 4
        else:
            v, = {x & ~r for f in marked[r] for x in private[f]}
            assert v.bit_count() == 1
            top = list(faces(r | v))
            if d == 2:
                whole.update(marked[r])
                top = [x for x in top if not marked[r].intersection(faces(x))]
            for i in range(0, len(top), 2):
                whole.add(top[i] & top[i+1] if i+1 < len(top) else faces(top[i])[0])
            budget += 3

        group = []
        for f in faces(r):
            if f not in marked[r]:
                var[f] = len(graph)
                group.append(len(graph))
                graph.append(set())
        if d == 1:
            fixed.update(marked[r])
        if d == 2:
            for f in marked[r]:
                var[f] = len(graph)
            group.append(len(graph))
            graph.append(set())
        if d in (0, 2):
            groups.append(group)

    assert len(whole) <= budget and all(whole.intersection(faces(x)) for x in family)
    records = {}
    for links in multi:
        if fixed.intersection(links):
            continue
        a = next(f for f in links if f in var)
        b = next(f for f in links if f != a)
        if b in var:
            add_edge(graph, var[a], var[b])
        else:
            assert b not in records
            records[b] = var[a]
    totals['records'] += len(records)
    for r in roots:
        if len(marked[r]) == 4:
            items = [records[f] for f in marked[r] if f in records]
            for a, b in pair_records(items):
                add_edge(graph, a, b)

    assignment = color(graph, groups, totals)
    omitted = [{f for f in var if assignment[var[f]] == j} for j in range(3)]
    for r in roots:
        d = len(marked[r])
        if d >= 3:
            quota = d-1
            for j in range(3):
                avail = [f for f in marked[r] if f not in records or assignment[records[f]] != j]
                if quota and len(avail) >= 2:
                    omitted[j].update(avail[:2])
                    quota -= 1
            assert not quota

    total = 0
    for missing in omitted:
        cover = set(owner) - missing
        for r in roots:
            pair = sorted(marked[r] & missing)
            if pair:
                a, b = pair
                assert len(private[a]) == len(private[b]) == 1
                cover.add(private[a][0] & private[b][0])
        assert all(f.bit_count() == 3 for f in cover)
        assert all(cover.intersection(faces(x)) for x in family)
        total += len(cover)
    assert total <= 9*len(roots)
    totals['families'] += 1


def main():
    if not __debug__:
        raise SystemExit("run without -O to enable assertions")
    check_parameters()
    check_simultaneous()
    totals = Counter()
    graph = [set() for _ in range(6)]
    for i, j in product([0, 1], [3, 4]):
        add_edge(graph, i, j)
    color(graph, [[0, 1, 2], [3, 4, 5]], totals)
    assert totals['complete component repairs'] == 1

    # Synthetic lists include repeated variables and absent records.
    count = 0
    for size in range(5):
        for items in product(range(4), repeat=size):
            if any(n > 2 for n in Counter(items).values()):
                continue
            constraints = pair_records(items)
            for colors in product(range(3), repeat=4):
                if all(colors[i] != colors[j] for i, j in constraints):
                    assert all(sum(colors[i] == c for i in items) <= 2 for c in range(3))
                    count += 1
    print("four-record assignments", count)

    # Four marked faces, each with a second obligation.
    base = 15
    roots = [base]
    extra = []
    for i, f in enumerate(faces(base)):
        x = 1 << (5 + 2*i)
        roots.append((f ^ (f & -f)) | x | (2*x))
        extra.append(f | x)
    planted = list(faces(31)) + extra + roots[1:]
    assert len(maximum(planted)) == len(roots)
    check_family(planted, roots, totals)
    assert totals['records'] == 4

    # Every subfamily on six points, one maximum packing per family.
    members = [number(c) for c in combinations(range(6), 4)]
    for mask in range(1 << len(members)):
        family = [members[b.bit_length()-1] for b in bits(mask)]
        check_family(family, maximum(family), totals)

    random = Random(719)
    for n in range(7, 11):
        candidates = [number(c) for c in combinations(range(n), 4)]
        for _ in range(160):
            random.shuffle(candidates)
            family = []
            degrees = Counter()
            for x in candidates:
                if all(degrees[f] < 3 for f in faces(x)):
                    family.append(x)
                    degrees.update(faces(x))
                if len(family) >= 22:
                    break
            check_family(family, maximum(family), totals)
    assert all(totals['marked ' + str(i)] for i in range(5))
    print("cover tests", dict(sorted(totals.items())))


if __name__ == '__main__':
    main()
