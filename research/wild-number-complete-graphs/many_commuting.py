"""Verify 43 distinct layouts for every root with five commuting colours."""

from itertools import combinations, permutations
from pathlib import Path

V = range(16)
X = range(1, 16)


def require(condition):
    if not condition:
        raise ValueError("invalid certificate")


def linear_maps():
    for basis in permutations(X, 4):
        p = [0]
        for v in basis:
            p += [x ^ v for x in p]
        if len(set(p)) == 16:
            yield p


def matchings(points, directions, edges=()):
    if not points:
        yield edges
        return
    x = min(points)
    for d in directions:
        y = x ^ d
        if y in points:
            yield from matchings(points - {x, y}, directions, edges + ((1 << x) | (1 << y),))


def prices(line, group, directions):
    cost = {}
    for item in line.split():
        edge, price = item.split("=")
        a, b = (int(x, 16) for x in edge)
        for p in group:
            mask = (1 << p[a]) | (1 << p[b])
            require(cost.setdefault(mask, int(price)) == int(price))
    require(set(cost) == {(1 << x) | (1 << y) for x, y in combinations(V, 2)
                          if x ^ y in directions})
    return cost


def layouts(lines, group):
    weights = {}
    for line in lines:
        w, *row = line.split()
        triples = [[int(x, 16) for x in s] for s in row]
        require(int(w) > 0 and len(row) == 5 and all(len(s) == 3 for s in row))
        require(sorted(x for t in triples for x in t) == list(X))
        for p in group:
            # An unordered partition has just one weight, even if generated repeatedly.
            blocks = tuple(sorted(sum(1 << p[x] for x in t) for t in triples))
            require(weights.setdefault(blocks, int(w)) == int(w))
    return weights


def check(data, maps):
    header, charges, *lines = data.splitlines()
    d = {int(x, 16) for x in header}
    require(len(d) == 10 and d <= set(X))
    keep = set(X) - d
    orbit = {tuple(sorted(p[x] for x in keep)) for p in maps}
    group = [p for p in maps if {p[x] for x in keep} == keep]
    require(len(orbit) * len(group) == len(maps))
    halves = keep == {1, 2, 3, 4, 5}
    if halves:
        # Allow independent linear parts and any translation on the upper half.
        upper = [list(range(8)) + p[8:] for p in group if p[8] == 8]
        group = [[q[p[x]] for x in V] for q in upper for p in group]
        require(len({tuple(p) for p in group}) == 512)
    cost = prices(charges, group, d)
    weights = layouts(lines, group)
    cap = max(weights.values())
    margin = sum(weights.values()) - sum(cost.values())

    # table[s] marks layouts having s as a union of two blocks.
    # layers[j] marks layouts with digit j of their weight set.
    table = [0] * (1 << 16)
    layers = [0] * cap.bit_length()
    for i, (blocks, w) in enumerate(weights.items()):
        for a, b in combinations((1,) + blocks, 2):
            table[a | b] |= 1 << i
        for j in range(w.bit_length()):
            if (w >> j) & 1:
                layers[j] |= 1 << i

    def loss(edges):
        lost = 0
        for e in edges[1:]:
            lost |= table[edges[0] | e]
        for a, b, c in combinations(edges[1:], 3):
            lost |= table[a | b | c]
        return sum((lost & mask).bit_count() << j for j, mask in enumerate(layers))

    for a in keep:
        for b in keep if halves else (a,):
            mate = [x ^ (a if x < 8 else b) for x in V]
            edges = [(1 << x) | (1 << y) for x, y in enumerate(mate) if x < y]
            require(loss(edges) == 0)

    count = 0
    for m in matchings(set(V), d):
        count += 1
        require(loss(m) <= sum(cost[e] for e in m))
    require(count > 0 and 42 * cap < margin)
    print(header, len(orbit), len(group), len(lines), count, len(weights),
          sum(weights.values()), sum(cost.values()), cap, margin, (margin + cap - 1) // cap)
    return orbit


def main():
    maps = list(linear_maps())
    require(len(maps) == 20160)
    seen = set()
    print("erased orbit maps seeds matchings distinct weight cost cap margin survivors")
    data = Path(__file__).with_suffix(".txt").read_text().strip().split("\n\n")
    require(any(row.splitlines()[0] == "6789abcdef" for row in data))
    for row in data:
        orbit = check(row, maps)
        require(not (seen & orbit))
        seen |= orbit
    require(seen == set(combinations(X, 5)))
    print(len(seen), "retained sets")


if __name__ == "__main__":
    main()
