"""Check physical fans, their bond alternatives, and laminar cut budgets."""

from collections import Counter, defaultdict
from itertools import combinations

from verify_unique_wide_residual_cuts import rank_two, rank_zero


def walk(start, adjacency, permitted=None):
    previous = {start: None}
    queue = [start]
    for x in queue:
        for y, label in adjacency[x]:
            if (permitted is None or y in permitted) and y not in previous:
                previous[y] = (x, label)
                queue.append(y)
    return previous


def path_to(v, previous):
    path = []
    while previous[v] is not None:
        v, label = previous[v]
        path.append(label)
    return path[::-1]


def local_test(arcs, roots, w, negative, signs):
    merged = object()
    u, v = roots
    ordered = arcs if negative else [(b, a) for a, b in arcs]
    ends = [(merged if a in roots else a, merged if b in roots else b)
            for a, b in ordered]
    vertices = {site for edge in ends for site in edge}
    native = defaultdict(list)
    for a, b in ends:
        native[a].append((b, None))
        native[b].append((a, None))
    flow = [0] * len(ends)
    for value in range(4):
        residual = defaultdict(list)
        for index, (a, b) in enumerate(ends):
            if flow[index]:
                residual[b].append((a, index))
            else:
                residual[a].append((b, index))
        prev = walk(merged, residual)
        if w not in prev or value == 3:
            break
        for index in path_to(w, prev):
            flow[index] ^= 1
    if value == 3:
        # Recover three paths separately so opposite root directions are checked.
        used = set()
        starts = Counter()
        for _ in range(3):
            carrying = defaultdict(list)
            for i, (a, b) in enumerate(ends):
                if flow[i] and i not in used:
                    carrying[a].append((b, i))
            path = path_to(w, walk(merged, carrying))
            starts[ordered[path[0]][0]] += 1
            used.update(path)
        first, second = sorted(roots, key=starts.get, reverse=True)
        assert starts == {first: 2, second: 1}
        repaired = [(b, a) if i in used else (a, b)
                    for i, (a, b) in enumerate(ordered)]
        repaired.append((first, second))
        outdegree = Counter(x for x, _ in repaired)
        assert all(outdegree[site] in (1, 4) for site in signs.keys() | set(roots))
        return None

    w_shore = set(walk(w, native, vertices - prev.keys()))
    complement = set(walk(merged, native, vertices - w_shore))
    shore = frozenset(vertices - complement)
    assert set(walk(w, native, shore)) == shore
    k = sum(b in shore and a not in shore for a, b in ends)
    width = sum((a in shore) != (b in shore) for a, b in ends)
    assert k == value <= 2
    inside = sum(a in shore and b in shore for a, b in ordered)
    outside = sum(a not in shore and b not in shore for a, b in ordered) + 1
    target_sign = -1 if negative else 1
    count_in = sum(signs[x] == target_sign for x in shore)
    count_out = sum(signs[x] == -target_sign for x in signs.keys() - shore)
    assert inside - len(shore) + 1 == 3*count_in + 1-k >= 2
    assert outside - (len(signs) + 2 - len(shore)) + 1 == 3*count_out + 4-k >= 2
    bias = sum(signs[x] for x in shore)
    assert target_sign*bias <= 0 and width == 3*abs(bias) + 2*k
    return shore, width, k, target_sign


def crossing(a, b):
    return bool(a & b and a - b and b - a)


def check_diagonals(arcs, witnesses):
    total = 0
    for (a, _, ka, sa), (b, _, kb, sb) in combinations(witnesses, 2):
        if not crossing(a, b):
            continue
        total += 1
        # Reverse if needed to make the first cut use entrants.
        directed = arcs if sa == -1 else [(y, x) for x, y in arcs]
        inside, p, q = a & b, a - b, b - a
        union = a | b
        if sa == sb:
            parts = sum((y in inside and x not in inside) +
                        (y in union and x not in union) for x, y in directed)
            diagonal = sum((x in p and y in q) or (x in q and y in p) for x, y in arcs)
        else:
            parts = sum((y in p and x not in p) +
                        (x in q and y not in q) for x, y in directed)
            diagonal = sum((x in inside and y not in union) or
                           (y in inside and x not in union) for x, y in arcs)
        assert parts + diagonal == ka + kb <= 4
    return total


def check_laminar(signs, witnesses):
    bags = {w: (d, sum(signs[x] for x in w)) for w, d, _, _ in witnesses}
    for reverse in (False, True):
        collection = []
        for w in sorted(bags, key=len, reverse=reverse):
            if all(not crossing(w, old) for old in collection):
                collection.append(w)
        maximal = [w for w in collection if not any(w < old for old in collection)]
        missed = {x for x in signs if not any(x in w and signs[x]*bags[w][1] <= 0
                                              for w in collection)}
        p = sum(len(w & missed) for w in maximal)
        neutral = sum(bags[w][1] == 0 for w in maximal)
        for w in maximal:
            assert abs(bags[w][1]) <= len(w & missed)
        root_core = (len(signs)+2) - sum(map(len, maximal))
        assert root_core == len(missed)-p+2
        assert root_core + len(maximal) <= len(missed)+neutral+2
        assert sum(bags[w][0] for w in maximal) <= 7*p+4*neutral


def check_family(arcs, roots):
    outdegree = Counter(v for v, _ in arcs)
    signs = {v: (1 if n == 4 else -1) for v, n in outdegree.items() if v not in roots}
    results = [local_test(arcs, roots, v, sign == -1, signs) for v, sign in signs.items()]
    witnesses = set(test for test in results if test is not None)
    crossings = check_diagonals(arcs, witnesses)
    check_laminar(signs, witnesses)
    return len(results), results.count(None), len(witnesses), crossings


if __name__ == '__main__':
    totals = [check_family(*rank_two(10)), check_family(*rank_zero(6))]
    tested, repairs, bonds, crossings = map(sum, zip(*totals))
    print(f'{tested} ordinary targets, {repairs} three-path repairs, '
          f'{bonds} distinct signed bond witnesses, {crossings} crossing pairs.')
