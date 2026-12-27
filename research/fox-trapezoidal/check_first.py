"""Count complementary rooted trees directly in small signed plane maps."""

from collections import Counter
from itertools import combinations, product


def signed_map(rotation, black, multiplicity):
    """Black/white cuts are negative. Parallel copies run in opposite orders."""
    darts = [[] for _ in rotation]
    edges = []
    for u, neighbors in enumerate(rotation):
        for v in neighbors:
            if u < v:
                edges.extend([(u, v)] * multiplicity(u, v))
    for u, neighbors in enumerate(rotation):
        for v in neighbors:
            ids = [2 * i + (u > v) for i, edge in enumerate(edges)
                   if edge == (min(u, v), max(u, v))]
            darts[u].extend(ids[::-1] if u > v else ids)
    following = {a ^ 1: b for row in darts for a, b in zip(row, row[1:] + row[:1])}
    face = {}
    count = 0
    for start in following:
        if start not in face:
            d = start
            while d not in face:
                face[d] = count
                d = following[d]
            count += 1
    if len(rotation) - len(edges) + count != 2:
        raise AssertionError("not a connected spherical map")
    dual = [(face[2 * i], face[2 * i + 1]) for i in range(len(edges))]
    pos = [(u in black) == (v in black) for u, v in edges]
    shade = {0: 0}
    for _ in range(count):
        for (f, g), flip in zip(dual, pos):
            if f in shade:
                shade[g] = shade[f] ^ flip
            if g in shade:
                shade[f] = shade[g] ^ flip
    if not all(shade[f] ^ shade[g] == flip for (f, g), flip in zip(dual, pos)):
        raise AssertionError("positive graph not even")
    primal = [(v, u) if shade[f] else (u, v) for (u, v), (f, _) in zip(edges, dual)]
    negative = [(g, f) if u in black else (f, g) for (u, v), (f, g) in zip(edges, dual)]
    return len(rotation), count, primal, negative, pos, (edges[0][0], dual[0][0])


def forest_rank(n, edges):
    labels = list(range(n))
    for u, v in edges:
        a, b = labels[u], labels[v]
        labels = [a if x == b else x for x in labels]
    return n - len(set(labels))


def agree(n, edges, selected, active, root):
    adjacency = [[] for _ in range(n)]
    for i in selected:
        u, v = edges[i]
        adjacency[u].append((v, i, 1))
        adjacency[v].append((u, i, 0))
    counts = [0, 0]
    seen = {root}
    queue = [root]
    for u in queue:
        for v, i, forward in adjacency[u]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
                if active[i]:
                    counts[1 - forward] += 1
    return tuple(counts) if len(seen) == n else None


def check(data, three_marks, reverse):
    n, m, primal, dual, pos, (root, face) = data
    if reverse:
        dual = [(v, u) for u, v in dual]
    neg = [not x for x in pos]
    for edges, flags in ((primal, pos), (dual, neg)):
        active = [edge for edge, flag in zip(edges, flags) if flag]
        if Counter(u for u, v in active) != Counter(v for u, v in active):
            raise AssertionError("not balanced")
    p = forest_rank(n, [uv for uv, a in zip(primal, pos) if a])
    q = forest_rank(m, [uv for uv, a in zip(dual, neg) if a])
    d = p + forest_rank(n, [uv for uv, a in zip(primal, neg) if a]) - (n - 1)
    counts = Counter()
    all_ids = set(range(len(primal)))
    for tree in combinations(range(len(primal)), n - 1):
        a = agree(n, primal, tree, pos, root)
        if a is not None:
            b = agree(m, dual, all_ids.difference(tree), neg, face)
            if b is None:
                raise AssertionError("dual complement disconnected")
            counts[a + b] += 1

    expected = {(a, p-j-a, c, q-j-c) for j in range(d+1)
                for a in range(p-j+1) for c in range(q-j+1)}
    if set(counts) != expected:
        raise AssertionError("support")
    tests = 0
    for point, value in counts.items():
        if not three_marks and sum(point[:2]) != p - 1:
            continue
        for r, s in combinations(range(4), 2):
            cross = r < 2 <= s
            if cross and not three_marks:
                continue
            step = [0, 0, 0, 0]
            step[r], step[s] = 1, 1 if cross else -1
            left = tuple(x - y for x, y in zip(point, step))
            right = tuple(x + y for x, y in zip(point, step))
            if left in counts and right in counts:
                tests += 1
                if value**2 < counts[left] * counts[right]:
                    raise AssertionError((point, left, right, counts))
    return sum(counts.values()), tests, d


def samples():
    for gaps, copies in product(((1, 1, 1), (1, 2, 2), (2, 3, 1)), repeat=2):
        n = sum(gaps)
        marks = {sum(gaps[:i]): copies[i] for i in range(3)}
        rotation = [[(i-1) % n, (i+1) % n] + ([n] if i in marks else [])
                    for i in range(n)] + [list(marks)]
        yield signed_map(rotation, {n}, lambda u, v: marks[u] if v == n else 1), True
    # Disjoint pieces, bridges, parallel edges, repeated face labels and higher ranks.
    grid = [[1, 3], [2, 4, 0], [5, 1], [4, 6, 0], [5, 7, 3, 1],
            [8, 4, 2], [7, 3], [8, 6, 4], [7, 5]]
    for bits in (10, 17, 21, 35, 41, 42, 49, 67, 80, 85, 90, 106, 165, 170, 213):
        black = {i for i in range(9) if bits >> i & 1}
        yield signed_map(grid, black, lambda u, v: 1 + ((u in black) == (v in black))), False


if __name__ == "__main__":
    total = checks = cases = 0
    ranks = Counter()
    for sample, marked in samples():
        for reverse in (False, True):
            trees, tests, rank = check(sample, marked, reverse)
            total += trees
            checks += tests
            cases += 1
            ranks[rank] += 1
    print(cases, "maps,", total, "tree pairs,", checks, "interior comparisons")
    print("coupling rank frequencies", dict(sorted(ranks.items())))
