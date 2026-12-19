"""Check the sharp example in TRIANGLE-FREE-REGIONS.md with Python 3.12+."""

from itertools import combinations


def arms():
    edges = []
    for a in (1, 9, 17):
        b = a + 1
        edges.extend([(0, a), (a, b)])
        for c in (a + 2, a + 5):
            edges.extend([(b, c), (c, c + 1), (c, c + 2)])
    return edges


def matchings(edges, i=0, chosen=0):
    if i == len(edges):
        yield chosen
        return
    yield from matchings(edges, i + 1, chosen)
    if all(not chosen >> j & 1 or edges[i].isdisjoint(edges[j]) for j in range(i)):
        yield from matchings(edges, i + 1, chosen | 1 << i)


def port_paths(edges):
    # The unique path is the symmetric difference of the two root paths.
    # Two ports at the same vertex only cost one, so omit such pairs.
    root_paths = {0: 0}
    degree = [0] * 25
    for i, (a, b) in enumerate(edges):
        degree[a] += 1
        degree[b] += 1
        root_paths[b] = root_paths[a] | 1 << i
    ports = [p for p, d in enumerate(degree) if d < 3]
    return [root_paths[x] ^ root_paths[y] for x, y in combinations(ports, 2)]


def feasible(edges, paths, matching, bound):
    excess = [p for p in paths
              if p.bit_count() + 1 - 2 * (p & matching).bit_count() > bound]
    # A cut must join two paired vertices. Each selected pair can pay just once.
    owner = {v: i for i, e in enumerate(edges) if matching >> i & 1 for v in e}
    allowed = {}
    for j, (a, b) in enumerate(edges):
        if a in owner and b in owner and owner[a] != owner[b]:
            allowed[1 << j] = {owner[a], owner[b]}

    def hit(todo, candidates):
        if not todo:
            return 0
        options = min((p & sum(candidates) for p in todo), key=int.bit_count)
        for e in candidates:
            if options & e:
                rest = [p for p in todo if not p & e]
                free = [f for f in candidates if allowed[e].isdisjoint(allowed[f])]
                chosen = hit(rest, free)
                if chosen is not None:
                    return e | chosen
        return None

    return hit(excess, list(allowed))


def main():
    edges = arms()
    paths = port_paths(edges)
    count = 0
    witness = None
    for matching in matchings(list(map(set, edges))):
        count += 1
        if feasible(edges, paths, matching, 4) is not None:
            raise AssertionError(f"unexpected bound-four solution at {matching}")
        if witness is None:
            deleted = feasible(edges, paths, matching, 5)
            if deleted is not None:
                witness = (matching, deleted)
    if count != 39744 or witness is None:
        raise AssertionError((count, witness))
    print(f"Bound four excluded for all {count} matchings")
    for label, mask in zip(("Match", "Delete"), witness):
        print(label, [e for i, e in enumerate(edges) if mask >> i & 1])


if __name__ == "__main__":
    main()
