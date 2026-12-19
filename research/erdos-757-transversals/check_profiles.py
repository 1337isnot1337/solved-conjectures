"""Exhaust the six-neighbor graphs in UNIFORM.md. No external dependencies."""

from itertools import combinations, permutations, product


PAIRS = ((0, 1), (2, 3), (4, 5))
VERTICES = range(6)
LINKS = tuple(e for e in combinations(VERTICES, 2) if e not in PAIRS)


def permutations_of_pairs():
    for order in permutations(PAIRS):
        for flips in product((False, True), repeat=3):
            yield sum((p[::-1] if flip else p for p, flip in zip(order, flips)), ())


def canonical(links):
    def image(perm):
        return tuple(sorted(tuple(sorted((perm[i], perm[j]))) for i, j in links))

    return min(map(image, permutations_of_pairs()))


def profiles():
    accepted = set()
    for bits in product((False, True), repeat=len(LINKS)):
        links = {edge for edge, present in zip(LINKS, bits) if present}
        graph = links.union(PAIRS)
        if any(graph.isdisjoint(combinations(choice, 2)) for choice in product(*PAIRS)):
            continue
        if any(
            tuple(sorted((v, i))) in links and tuple(sorted((v, j))) in links
            for i, j in set(LINKS) - links
            for v in VERTICES
        ):
            continue
        accepted.add(canonical(links))
    return sorted(accepted, key=lambda p: (len(p), p))


def maximal_neighbor_cliques(graph):
    cliques = [
        set(vs) for size in range(1, 7) for vs in combinations(VERTICES, size)
        if set(combinations(vs, 2)) <= graph
    ]
    return [c for c in cliques if not any(c < d for d in cliques)]


def main():
    expected = (
        ("02 03 12 13", "222200", [5]),
        ("02 03 14 15", "221111", [4, 4]),
        ("02 03 04 15 24 34", "312231", [5]),
        ("02 04 13 15 24 35", "222222", [4, 4]),
        ("02 03 04 05 24 25 34 35", "403333", [6]),
        ("02 03 04 05 12 13 14 15 24 25 34 35", "444444", [7]),
    )
    found = []
    for links in profiles():
        edges = " ".join(f"{i}{j}" for i, j in links)
        degrees = "".join(str(sum(v in e for e in links)) for v in VERTICES)
        cliques = maximal_neighbor_cliques(set(links).union(PAIRS))
        large = sorted(1 + len(c) for c in cliques if len(c) >= 3)
        found.append((edges, degrees, large))
        print(f"{edges:36}  {degrees}  {large}")
    if tuple(found) != expected:
        raise AssertionError("the local classification changed")
    print(f"Checked {2**len(LINKS)} graphs, {len(found)} profiles")


if __name__ == "__main__":
    main()
