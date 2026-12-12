"""Replay triangle certificates, a tight rank test, and quintic incidence counts."""

from collections import Counter
from itertools import product

from verify_triangle_tree_boundary_paths import triangle_trees


def physical_responses(order, edges):
    reached = {(0,) * order}
    for u, v in edges:
        updated = set()
        for row in reached:
            for sign in (-1, 1):
                moved = list(row)
                moved[u] = (moved[u] + sign) % 3
                moved[v] = (moved[v] - sign) % 3
                updated.add(tuple(moved))
        reached = updated
    return reached


def check_single_banks():
    kinds = Counter()
    tests = 0
    for order in range(3, 7):
        for faces, edges, colours in triangle_trees(order):
            degrees = Counter(v for edge in edges for v in edge)
            if max(degrees.values()) > 5:
                continue
            rows = physical_responses(order, edges)
            outside = [0] * order
            outside[colours.index(1)] = 1
            outside[colours.index(0)] = -1
            for coeffs in product(range(3), repeat=len(faces)):
                base = [sum(c for c, face in zip(coeffs, faces) if i in face)
                        for i in range(order)]
                for moment in range(3):
                    row = tuple((v + moment * shift) % 3 for v, shift in zip(base, outside))
                    allowed = any((c + slope * moment) % 3 == 0
                                  for c in coeffs for slope in range(3))
                    assert (row in rows) == allowed
                    tests += 1
            counts = Counter(degrees.values())
            ears, spines, fours, fives = [counts[j] for j in range(2, 6)]
            delta = ears - spines
            slack = 2 * ears - 4 + fours + fives
            assert 2 * ears + spines - fives == 6
            assert len(edges) == 5 - 2 * delta + 2 * slack
            assert 2 * delta == 3 * slack - 3 * fours - 5 * fives
            assert slack >= 0 and (slack == 0) == (order == 4)
            assert order <= 4 + 2 * slack
            kinds[order] += 1
    return sum(kinds.values()), tests


def incidence_rank(banks):
    sites = set().union(*banks) if banks else set()
    components = list(map(set, banks))
    joined = []
    for component in components:
        separate = []
        for old in joined:
            if component & old:
                component |= old
            else:
                separate.append(old)
        joined = separate + [component]
    return sum(map(len, banks)) - len(banks) - len(sites) + len(joined)


def check_rank_threshold():
    # Three edge-disjoint triangles on six sites need not have enough cycle
    # rank. Gluing the diamonds round a ring crosses the threshold.
    examples = [
        [(0, 1, 2), (2, 3, 4), (4, 5, 0)],
        [(0, 1, 2, 3), (2, 3, 4, 5), (0, 1, 4, 5)],
        [(0, 1, 2, 3), (2, 3, 4, 5), (4, 5, 6, 7), (0, 1, 6, 7)],
    ]
    tested = 0
    for marked in examples:
        banks = [set(b) for b in marked]
        full = (1 << len(banks)) - 1
        for mask in range(1, full + 1):
            chosen = [b for i, b in enumerate(banks) if mask & (1 << i)]
            h = incidence_rank(chosen)
            proper_ranks = []
            for submask in range(1, mask):
                if submask & ~mask:
                    continue
                subset = [b for i, b in enumerate(banks) if submask & (1 << i)]
                proper_ranks.append((incidence_rank(subset), len(subset)))
            if h < len(chosen) or any(r >= size for r, size in proper_ranks):
                continue
            assert all(h - r >= len(chosen) - size for r, size in proper_ranks)
            vertices = sorted(set().union(*chosen))
            labels = {v: i for i, v in enumerate(vertices)}
            edges = []
            for i, b in enumerate(marked):
                if not mask & (1 << i):
                    continue
                if len(b) == 3:
                    a, c, d = b
                    edges.extend([(a, c), (a, d), (c, d)])
                else:
                    # Each pair of consecutive banks uses its shared edge
                    # in only one bank, including the final wraparound.
                    ears, middle = (b[:2], b[2:]) if i < len(marked) - 1 else (b[2:], b[:2])
                    edges.extend([(u, v) for u in ears for v in middle] + [middle])
            assert len({tuple(sorted(e)) for e in edges}) == len(edges)
            responses = physical_responses(len(vertices), [(labels[u], labels[v]) for u, v in edges])
            assert len(responses) == 3 ** (len(vertices) - 1)
            tested += len(responses)
    assert tested > 0
    return tested


def check_native_sites():
    records = []
    for r in range(6):
        for n2, n3, n4, n5 in product(range(3), repeat=4):
            if r + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5 != 5:
                continue
            delta = n2 - n3
            assert delta <= 2 * r
            if r == 0:
                assert delta == 0
            if r and delta == 2 * r:
                assert (r, n2) == (1, 2)
            records.append((r, n2, n3, n4, n5))
    # Independent Euler counts for bounded membership profiles.
    for p0, p1, p2 in product(range(4), range(10), range(20)):
        for banks in range(1, 12):
            for parts in range(1, banks + 1):
                h = p2 - banks + parts
                if h < 0 or h > banks - parts:
                    continue
                twice_bare = 5 * (p0 + p1 + p2) - 4 * (p1 + 2 * p2) + 6 * banks
                assert twice_bare == 5 * p0 + p1 + 3 * (banks - h + parts)
                if twice_bare == 8:
                    assert (p0, p1, parts, banks - h) == (0, 2, 1, 1)
    return len(records)


def rank_mod_three(rows):
    pivots = {}
    for raw in rows:
        row = [x % 3 for x in raw]
        for p in sorted(pivots):
            if row[p]:
                scale = row[p]
                row = [(x - scale * y) % 3 for x, y in zip(row, pivots[p])]
        first = next((i for i, x in enumerate(row) if x), None)
        if first is not None:
            pivots[first] = [(x * row[first]) % 3 for x in row]
    return len(pivots)


def check_rank_normalization():
    # Each bank has three possible equations. First two coefficients act on
    # cycle space, last three on the prescribed bare row.
    families = [
        [(0, 0, 1, 0, 0), (1, 0, 0, 1, 0), (0, 1, 0, 0, 1)],
        [(1, 0, 0, 0, 1), (1, 0, 1, 1, 0), (0, 1, 0, 1, 1)],
        [(0, 0, 0, 1, 0), (1, 0, 0, 0, 0), (1, 1, 0, 0, 0)],
    ]
    target = {0: families[0][1], 1: families[1][2]}
    def response(forms):
        return {v[2:] for v in product(range(3), repeat=5)
                if all(sum(a * b for a, b in zip(row, v)) % 3 == 0 for row in forms)}

    checked = moves = 0
    for chosen in product(*families):
        forms = list(chosen)
        allowed = response(forms)
        while True:
            restricted = [row[:2] for row in forms]
            rank = rank_mod_three(restricted)
            if rank == 2:
                break
            i, form = next((i, t) for i, t in target.items()
                           if rank_mod_three(restricted + [t[:2]]) > rank)
            forms[i] = form
            larger = response(forms)
            assert allowed <= larger
            allowed = larger
            moves += 1
        assert len(allowed) >= 9
        checked += 1
    assert moves
    for q in (3, 4):
        torus = list(product((1, 2), repeat=q))
        for w in product(range(3), repeat=q):
            meets = any(sum(x * y for x, y in zip(w, b)) % 3 == 0 for b in torus)
            assert meets == (sum(x != 0 for x in w) != 1)
    return checked, moves


if __name__ == "__main__":
    banks, rows = check_single_banks()
    print(f"{banks} triangle-trees, {rows} physical demand checks")
    print(f"{check_rank_threshold()} balanced demands on rank-minimal bank unions")
    print(f"{check_native_sites()} exhaustive native site profiles")
    choices, moves = check_rank_normalization()
    print(f"{choices} choices of linear forms, {moves} support-preserving exchanges")
