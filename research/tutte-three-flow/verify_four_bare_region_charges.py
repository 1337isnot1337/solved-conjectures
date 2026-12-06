"""Replay regional charges at four bare edges with no degree-five bank site."""

from itertools import combinations, product


def partitions(vertices):
    if not vertices:
        yield ()
        return
    first, *rest = vertices
    for partition in partitions(rest):
        yield ((first,), *partition)
        for index, block in enumerate(partition):
            yield (*partition[:index], (first, *block), *partition[index + 1 :])


def bare_graphs(degrees):
    # Away from 0 and 1 all bare endpoints are leaves.
    result = {}
    for edges in combinations(combinations(range(len(degrees)), 2), 4):
        actual = tuple(sum(site in pair for pair in edges) for site in range(len(degrees)))
        if actual == degrees:
            result.setdefault((0, 1) in edges, edges)
    assert len(result) == 2
    return result.values()


def region_options(block, bare_degree, boundary):
    terminals = sum(site >= 2 or bare_degree[site] == 3 for site in block)
    low = sum(site < 2 and bare_degree[site] >= 2 for site in block)
    for sources in range(3):
        selected = sources + 1 - terminals
        incoming = 2 - sources - low
        width = 2 * (2 * selected + incoming) + boundary
        if selected >= 0 and incoming >= 0 and width >= 4:
            yield sources, terminals, selected, incoming, width


def survives_four_cuts(blocks, rows, bare_degree, crossing_edge):
    sizes = [
        max(len(block), 3 if row[0] or any(v < 2 and bare_degree[v] == 1 for v in block) else 1)
        for block, row in zip(blocks, rows)
    ]
    cuts = [i for i, row in enumerate(rows) if row[4] == 4 and sizes[i] >= 2]
    for left, right in combinations(cuts, 2):
        outside = set(range(len(rows))) - {left, right}
        if sum(sizes[i] for i in outside) > 2:
            return False
        # With no incoming arc the ears of either selected diamond must be
        # outside both shores. Its two ears cannot be the ends of a bare edge.
        outside_sites = {site for i in outside for site in blocks[i]}
        ordinary = any(
            rows[i][:4] == (2, 2, 1, 0) and min(blocks[i]) >= 2 for i in (left, right)
        )
        if ordinary and rows[left][3] == rows[right][3] == 0 and outside_sites == set(crossing_edge):
            return False
    return True


def verify_budget(degrees):
    high = sum(d == 1 for d in degrees[:2])
    tested = survivors = 0
    for edges in bare_graphs(degrees):
        for blocks in partitions(list(range(len(degrees)))):
            owner = {v: i for i, block in enumerate(blocks) for v in block}
            crossing = [pair for pair in edges if owner[pair[0]] != owner[pair[1]]]
            if len(crossing) != 1:
                continue
            boundary = [sum(v in crossing[0] for v in block) for block in blocks]
            options = [list(region_options(block, degrees, b)) for block, b in zip(blocks, boundary)]
            for rows in product(*options):
                if sum(row[0] for row in rows) > 2 + high:
                    continue
                tested += 1
                if not survives_four_cuts(blocks, rows, degrees, crossing[0]):
                    continue
                survivors += 1
                assert high == 2 and owner[0] != owner[1]
                internal = [owner[a] for a, b in edges if owner[a] == owner[b]]
                assert len(set(internal)) == 3
                assert sorted(rows[i][:4] for i in internal) == [(1, 1, 1, 1)] * 2 + [(2, 2, 1, 0)]
                assert {i for i in internal if rows[i][0] == 1} == {owner[0], owner[1]}
                assert all(rows[owner[v]][:4] == (0, 1, 0, 2) for v in crossing[0])
    return tested, survivors


def verify_six_site_bank():
    sites = range(1, 7)
    edges = {pair for pair in combinations(sites, 2) if pair[1] - pair[0] <= 2}
    faces = {frozenset(t) for t in combinations(sites, 3) if all(p in edges for p in combinations(t, 2))}
    matchings = []
    for a, b in combinations(faces, 2):
        c, d = faces - {a, b}
        if len(a & b) == 2 and len(c & d) == 2:
            matchings.append({tuple(sorted(a ^ b)), tuple(sorted(c ^ d))})
    assert matchings and all(pairs == {(1, 4), (3, 6)} for pairs in matchings)
    for x, y in product((1, 6), (3, 4)):
        assert tuple(sorted((x, y))) in edges or any(
            tuple(sorted((x, z))) in edges and tuple(sorted((z, y))) in edges for z in sites
        )


if __name__ == "__main__":
    verify_six_site_bank()
    outcomes = [verify_budget(tuple([1, low] + [1] * (7 - low))) for low in (3, 2, 1)]
    assert outcomes[0][1] == outcomes[1][1] == 0 and outcomes[2][1] > 0
    print("Regional budget assignments before and after native four-cut tests:", outcomes)
