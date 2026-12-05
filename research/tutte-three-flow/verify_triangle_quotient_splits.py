"""Exact local split counts and native flow reconstruction on a Cartesian square."""

from collections import Counter, defaultdict, deque
from itertools import combinations
from random import Random


def check_local_counts():
    triangle_legs = [set(pair) for pair in ((0, 1), (2, 3), (4, 5), (6, 7))]
    banks = [set(bank) for bank in combinations(range(8), 4)
             if all(len(set(bank) & pair) == 1 for pair in triangle_legs[:2])
             and len(set(bank) & triangle_legs[2]) in (0, 2)]
    assert len(banks) == 8
    histogram = Counter()
    for degree in (1, 4, 7):
        for outgoing in map(set, combinations(range(8), degree)):
            mixed = sum(len(outgoing & legs) == 1 for legs in triangle_legs)
            active = sum((2 * len(bank & outgoing) - 4) % 3 != 0 for bank in banks)
            # Cube the claimed probability bound to check it in integer arithmetic.
            assert active ** 3 * 2 ** mixed <= 2 * len(banks) ** 3
            if degree == 4:
                histogram[mixed, active] += 1
    assert histogram == {(0, 0): 2, (0, 8): 4, (2, 0): 8, (2, 4): 32,
                         (2, 6): 8, (4, 4): 16}
    return histogram


def prism_square_triangles(length):
    prism = [(layer * length + i, layer * length + (i + 1) % length)
             for layer in (0, 1) for i in range(length)]
    prism.extend((i, length + i) for i in range(length))
    star = defaultdict(list)
    for i, (u, v) in enumerate(prism):
        star[u].append(i)
        star[v].append(i)
    assert all(len(t) == 3 for t in star.values())
    triangles = []
    size = len(prism)
    for i in range(size):
        for t in star.values():
            triangles.append(tuple(i * size + j for j in t))
            triangles.append(tuple(j * size + i for j in t))
    return size * size, triangles


def match_distinct(choices):
    owner = {}

    def assign(v, seen):
        for label in choices[v]:
            if label in seen:
                continue
            seen.add(label)
            if label not in owner or assign(owner[label], seen):
                owner[label] = v
                return True
        return False

    assert all(assign(v, set()) for v in choices)
    return owner


def choose_forest(incidence, triangle_count):
    owner = match_distinct(dict(enumerate(incidence)))
    reverse = defaultdict(list)
    for label, v in owner.items():
        for other in incidence[v]:
            if other != label:
                reverse[other].append(label)
    roots = set(range(triangle_count)) - set(owner)
    choices = {r: [v for v, labels in enumerate(incidence) if r in labels]
               for r in roots}
    pinned_sites = match_distinct(choices)
    assigned = {site: label for label, site in owner.items()}
    next_label = {assigned[v]: root for v, root in pinned_sites.items()}
    queue = deque(roots | set(next_label))
    while queue:
        other = queue.popleft()
        for label in reverse[other]:
            if label not in next_label:
                next_label[label] = other
                queue.append(label)
    assert set(owner) == set(next_label) and roots <= set(next_label.values())
    return {v: (label, next_label[label]) for label, v in owner.items()}, roots


def lift_split(triangles, incidence, designated, roots, random):
    equations = defaultdict(list)
    bank_zero = set()
    for v, labels in enumerate(incidence):
        a, b = designated[v]
        intact = random.choice(sorted(set(labels) - {a, b}))
        first = random.choice((-1, 1))
        second = random.choice((-1, 1))
        bank_zero.update(((v, intact, 1), (v, intact, -1),
                          (v, a, first), (v, b, second)))
        equations[a].append((b, first * second))
        equations[b].append((a, first * second))
    signs = dict.fromkeys(roots, 1)
    stack = list(roots)
    while stack:
        label = stack.pop()
        for other, target in equations[label]:
            wanted = signs[label] * target
            if other in signs:
                assert signs[other] == wanted
            else:
                signs[other] = wanted
                stack.append(other)
    assert len(signs) == len(triangles)
    div, degree = Counter(), Counter()
    edges = set()
    for label, triangle in enumerate(triangles):
        for i, v in enumerate(triangle):
            w = triangle[(i + 1) % 3]
            u_end = (v, (v, label, 1) not in bank_zero)
            v_end = (w, (w, label, -1) not in bank_zero)
            edges.add(frozenset((u_end, v_end)))
            div[u_end] += signs[label]
            div[v_end] -= signs[label]
            degree[u_end] += 1
            degree[v_end] += 1
    assert len(edges) == 3 * len(triangles)
    for v in range(len(incidence)):
        u, w = (v, False), (v, True)
        assert degree[u] == degree[w] == 4
        edges.add(frozenset((u, w)))
        assert abs(div[u]) == 2 and div[u] == -div[w]
        matched_value = -div[u] % 3
        assert matched_value in (1, 2)
        assert (div[u] + matched_value) % 3 == (div[w] - matched_value) % 3 == 0

    adjacent = defaultdict(set)
    for a, b in edges:
        adjacent[a].add(b)
        adjacent[b].add(a)
    assert all(not adjacent[a] & adjacent[b] for a, b in edges)


if __name__ == "__main__":
    counts = check_local_counts()
    print(f"Checked {sum(counts.values())} balanced stars and 16 nonbalanced stars")
    n, cells = prism_square_triangles(4)
    incident = [[] for _ in range(n)]
    for label, triangle in enumerate(cells):
        for site in triangle:
            incident[site].append(label)
    assert all(len(row) == 4 for row in incident)
    template, roots = choose_forest(incident, len(cells))
    random = Random(375)
    for _ in range(128):
        lift_split(cells, incident, template, roots, random)
    print(f"Verified 128 complete physical lifts on {2*n} vertices, "
          f"{len(cells)} quotient triangles, {len(roots)} forest components")
