"""Check the two different orientations around the same admissible puncture."""

from collections import Counter, defaultdict, deque

from verify_punctured_orientation_crossing_bonds import local_test


def quotient_prism(m):
    # Q is the Cartesian product of an even cycle and a single edge.
    return [((i, rail), ((i + 1) % m, rail)) for i in range(m)
            for rail in (0, 1)] + [((i, 0), (i, 1)) for i in range(m)]


def directed_path(arcs, start, target):
    adjacency = defaultdict(list)
    for a, b in arcs:
        adjacency[a].append(b)
    parent = {start: None}
    queue = deque([start])
    while queue:
        a = queue.popleft()
        if a == target:
            break
        for b in adjacency[a]:
            if b not in parent:
                parent[b] = a
                queue.append(b)
    assert target in parent
    path = []
    while target != start:
        a = parent[target]
        path.append((a, target))
        target = a
    return path[::-1]


def verify(m):
    assert m % 2 == 0 and m >= 8
    u, v = "u", "v"
    bad = []
    horizontal = set()
    for a, b in quotient_prism(m):
        if sum(a) % 2:
            a, b = b, a
        for j in range(4):
            edge = ((a, j), (b, j))
            horizontal.add(frozenset(edge))
            bad.append(edge)
    for i in range(m):
        for rail in (0, 1):
            q = (i, rail)
            bad.extend(((q, j), (q, (j + 1) % 4)) for j in range(4))

    mark = {}
    for i, root in [(0, u), (1, u), (m // 2, v), (m // 2 + 1, v)]:
        j = 2 * (i % 2)
        edge = frozenset([((i, 0), j), ((i, 1), j)])
        mark[edge] = root

    def split(arcs):
        result = []
        for a, b in arcs:
            root = mark.get(frozenset((a, b)))
            if root is None:
                result.append((a, b))
            else:
                result.extend(((a, root), (root, b)))
        return result

    punctured = split(bad)
    signs = {x: (1 if count == 4 else -1) for x, count in Counter(
        a for a, _ in punctured).items() if x not in (u, v)}
    assert all(local_test(punctured, (u, v), x, sign == -1, signs)[2] <= 1
               for x, sign in signs.items())

    ordinary = set(signs)
    def group(x):
        return x[0] if x in ordinary else x

    projection = [(group(a), group(b)) for a, b in punctured if group(a) != group(b)]
    q_path = directed_path(projection + [(b, a) for a, b in projection], u, v)
    lower = len(q_path) - 1
    assert lower == m // 2
    flip_counts = []
    # The two alternating perfect matchings of each four-cycle, and the rungs.
    for matching in ("even cycle links", "odd cycle links", "rungs"):
        strong = []
        for a, b in bad:
            is_transverse = frozenset((a, b)) in horizontal
            if matching == "rungs":
                matched = is_transverse and a[0][1] != b[0][1]
            elif is_transverse:
                matched = False
            else:
                matched = a[1] % 2 == (matching == "odd cycle links")
            if (sum(a[0]) + a[1]) % 2 == matched:
                strong.append((a, b))
            else:
                strong.append((b, a))
        start = split(strong)
        path = set(directed_path(start, u, v))
        repaired = [(b, a) if (a, b) in path else (a, b) for a, b in start]
        ordinary_out = Counter(a for a, _ in repaired)
        ordinary_out[v] += 1
        assert all(ordinary_out[x] in (1, 4) for x in ordinary | {u, v})
        flips = {x for x in ordinary if (ordinary_out[x] == 4) != (signs[x] == 1)}
        # The order of the two split arcs depends on the input orientation.
        actual_arcs = set(repaired)
        changed = {(a, b) for a, b in punctured if (b, a) in actual_arcs}
        touched = Counter(group(x) for a, b in changed if group(a) != group(b)
                          for x in (a, b) if x in ordinary)
        assert touched == Counter({q: 3 * count for q, count in
                                   Counter(group(x) for x in flips).items()})
        projected_changes = [(group(a), group(b)) for a, b in changed if group(a) != group(b)]
        change_path = directed_path(projected_changes + [(b, a) for a, b in projected_changes], u, v)
        assert len(flips) >= len(change_path) - 1 >= lower
        flip_counts.append(len(flips))
    return len(signs), lower, flip_counts


if __name__ == "__main__":
    for period in (8, 12, 20):
        sites, minimum, actual = verify(period)
        print(f"{sites} blocked targets; universal sign-distance bound {minimum}; "
              f"three full-flow sign distances {actual}")
