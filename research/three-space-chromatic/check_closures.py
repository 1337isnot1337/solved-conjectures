"""Finite cross-checks for the six-closure argument. Uses only Python's library."""

from itertools import combinations


def require(test, message):
    if not test:
        raise ValueError(message)


def subsets(universe, size):
    return [frozenset(x) for x in combinations(sorted(universe), size)]


def nonfaces(vertices, triangles):
    """All minimal nonfaces with at most three elements, no isolated points."""
    faces = [set(t) for t in triangles]
    out = set()
    for n in (1, 2, 3):
        for s in subsets(vertices, n):
            if not any(s <= f for f in faces) and not any(t < s for t in out):
                out.add(s)
    return out


def disjoint_edges(states):
    return {frozenset((a, b)) for a, b in combinations(states, 2) if a.isdisjoint(b)}


def matching_cases():
    # Every matching of size q on six vertices is equivalent to the first q.
    total = 0
    for q in range(3):
        edges = list(map(frozenset, ("ab", "cd")[:q]))
        triples = [s for s in subsets("abcdef", 3) if not any(t <= s for t in edges)]
        states = edges + triples
        colors = {s: j for j, s in enumerate(edges)}
        for s in triples:
            for j, edge in enumerate(edges):
                if s.isdisjoint(edge):
                    require(s not in colors, "two forced colors")
                    colors[s] = 1 - j
        for s in triples:
            opposite = frozenset("abcdef") - s
            if s not in colors:
                colors[s] = 1 - colors.get(opposite, 1)
        for x, y in disjoint_edges(states):
            require(colors[x] != colors[y], "matching bipartition")
        total += len(states)
    return total


def check():
    poles = ["abc", "abd", "acd", "bce", "bde", "cde"]
    require(nonfaces("abcde", poles) == set(map(frozenset, ("ae", "bcd"))),
            "bipyramid nonfaces")
    faces = ["vab", "vbc", "vca", "xab", "xac", "ybc", "xyb", "xyc"]
    cycle = list(map(frozenset, ("vx", "ay", "xbc", "vy", "abc")))
    require(nonfaces("abcvxy", faces) == set(cycle), "degree-three nonfaces")
    edges = {frozenset((x, y)) for x, y in zip(cycle, cycle[1:] + cycle[:1])}
    require(disjoint_edges(cycle) == edges, "five-cycle")
    require(cycle[0] | cycle[1] | cycle[4] == frozenset("abcvxy"),
            "three covering groups")
    num = matching_cases()
    pairs = set(map(frozenset, ("ab", "cd", "ef")))
    octa = [t for t in subsets("abcdef", 3) if all(t & pair for pair in pairs)]
    require(len(octa) == 8 and nonfaces("abcdef", octa) == pairs,
            "octahedron")
    print(f"Checked bipyramid, five-cycle, {num} states in three matching cases "
          "and eight octahedral faces.")


if __name__ == "__main__":
    check()
