"""Check the common-tree face formula, nested prefixes and cap orientations."""

from collections import defaultdict
from itertools import combinations, permutations, product
from math import comb

from verify_triangle_tree_boundary_paths import triangle_trees


def component(adj, start, avoid):
    seen = {start}
    stack = [start]
    while stack:
        for w in adj[stack.pop()]:
            if w != avoid and w not in seen:
                seen.add(w)
                stack.append(w)
    return seen


def exact_potential(faces, adj, target, incoming):
    potential = {v: int(v not in incoming) for v in faces[target]}
    stack = [(target, None)]
    while stack:
        v, previous = stack.pop()
        for w in adj[v]:
            if w == previous:
                continue
            if isinstance(w, int):
                left, right = v
                apex = next(a for a in faces[w] if a not in v)
                value = (-potential[left] - potential[right]) % 3
                assert potential.setdefault(apex, value) == value
            stack.append((w, v))
    return potential


def check_tree(faces, colors):
    adj = defaultdict(list)
    for f, sites in enumerate(faces):
        for edge in combinations(sorted(sites), 2):
            adj[edge].append(f)
            adj[f].append(edge)
    home = [next(f for f, sites in enumerate(faces) if v in sites) for v in range(len(colors))]
    linear_rows = {}
    for f, sites in enumerate(faces):
        directions = {edge: component(adj, edge, f) for edge in adj[f]}
        for incoming, outgoing in permutations(adj[f], 2):
            pivot, = set(incoming) & set(outgoing)
            new, = set(outgoing) - set(incoming)
            third, = set(adj[f]) - {incoming, outgoing}
            values = [2] * 3
            values[colors[pivot]] = 0
            values[colors[new]] = 1
            phi = exact_potential(faces, adj, f, incoming)
            right = set()
            spikes = set()
            for v, h in enumerate(home):
                exceptional = h in directions[third] and colors[v] == colors[pivot]
                uses_right = h in directions[outgoing] or (h == f or h in directions[third]) and colors[v] == colors[new]
                if exceptional:
                    spikes.add(v)
                if uses_right:
                    right.add(v)
                predicted = values[colors[v]] * uses_right - exceptional
                assert predicted % 3 == phi[v]
            linear_rows[f, incoming, outgoing] = (colors[pivot], colors[new], right, spikes)

    for start in (e for e in adj if isinstance(e, tuple)):
        stack = [(start, None, {}, set())]
        while stack:
            at, previous, last, spikes = stack.pop()
            for nxt in adj[at]:
                if nxt == previous:
                    continue
                updated = last
                seen_spikes = spikes
                if isinstance(at, int):
                    a, b, right, local = linear_rows[at, previous, nxt]
                    assert (a, b) not in last or right <= last[a, b]
                    assert spikes.isdisjoint(local)
                    updated = {**last, (a, b): right}
                    seen_spikes = spikes | local
                stack.append((nxt, at, updated, seen_spikes))
    return len(linear_rows)


def divergences(edges, n):
    for signs in product((-1, 1), repeat=len(edges)):
        d = [0] * n
        for (u, v), x in zip(edges, signs):
            d[u] += x
            d[v] -= x
        yield tuple(x % 3 for x in d)


def check_caps():
    assert all(0 in d for d in divergences([(0, 1), (1, 2), (2, 0)], 3))
    assert all(any(d) for d in divergences(list(combinations(range(4), 2)), 4))
    for b in range(3):
        for t, s in product((-1, 1), repeat=2):
            assert {(b + x) % 3 for x in (0, t, t + s, s)} == {0, 1, 2}
        for shift, u, v in product((-1, 1), repeat=3):
            pair_moments = {(base + sign * current) % 3
                            for base, current in ((b, u), (b + shift, v))
                            for sign in (-1, 1)}
            assert 0 in pair_moments and any(pair_moments)
        for u, v in product((1, 2), repeat=2):
            allowed = (u == v) if b == 0 else (u != -b % 3 or v != -b % 3)
            assert ((u + v) % 3 != b) == allowed
    for m, l, bound in ((530, 12, 4 * 530 - 3), (530, 4, 4 * 530 - 3),
                         (42, 5, 83), (86, 7, 171)):
        assert comb(m, l) > bound * comb(m - 2, l - 2)


if __name__ == '__main__':
    check_caps()
    rows = 0
    for n in range(3, 8):
        for faces, edges, colors in triangle_trees(n):
            if max(sum(v in e for e in edges) for v in range(n)) <= 5:
                rows += check_tree(faces, colors)
    print(f'Checked {rows} oriented face rows, path nesting, cap divergences and matching clauses')
