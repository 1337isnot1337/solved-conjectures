"""Finite cross-checks for the six- and seven-support arguments. Uses only Python's library."""

from itertools import combinations, product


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


def shell_cases():
    signs = (-1, 1)
    vertices = list(product(range(3), signs))
    faces = list(product(signs, repeat=3))

    def incident(v, s):
        return s[v[0]] == v[1]

    for v in vertices:
        selected = [s for s in faces if incident(v, s)]
        require(len(selected) == 4, "star")
        require(set(selected + [tuple(-e for e in s) for s in selected]) == set(faces),
                "all orthants")
    edges = 0
    for v, w in combinations(vertices, 2):
        if v[0] == w[0]:
            continue
        common = [s for s in faces if incident(v, s) and incident(w, s)]
        require(len(common) == 2 and common[0] != tuple(-e for e in common[1]),
                "two nonparallel witnesses")
        edges += 1
    require(edges == 12, "exception count")
    choices = []
    for pattern in product(signs, repeat=len(faces)):
        sides = [[v for v in vertices if all(b == side for s, b in zip(faces, pattern)
                                             if incident(v, s))] for side in signs]
        if all(sides):
            a, b = sides
            require(len(a) == len(b) == 1 and a[0][0] == b[0][0], "opposite pair")
            choices.append(tuple(b for s, b in zip(faces, pattern) if s[0] == 1))
    require(len(choices) == 6 and all(sum(i != j for i, j in zip(x, y)) >= 2
                                       for x, y in combinations(choices, 2)),
            "transition cost")
    # Even without a general position assumption, each vertex on a critical
    # chain has at least four neighbours if the graph avoids four-cliques.
    small = list(combinations(range(5), 3))
    count = 0
    for mask in range(1, 1 << len(small)):
        chain = [f for j, f in enumerate(small) if mask & (1 << j)]
        incidences = {e: sum(set(e) <= set(f) for f in chain)
                      for e in combinations(range(5), 2)}
        if 1 in incidences.values():
            continue
        require(any(all(incidences[e] for e in combinations(t, 2))
                    for t in combinations(range(5), 4)), "critical patch")
        count += 1
    require(3 * 11**2 * 5**2 < 3**2 * 32**2 and (2 * edges - 4) * 3 == 12 * 5,
            "area inequalities")
    print(f"Checked {edges} edges, 256 sign strings, {len(choices)} ordered choices "
          f"and {count} critical families on at most five labels.")


if __name__ == "__main__":
    check()
    shell_cases()
