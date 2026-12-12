"""Finite checks in the six-colour lower bounds for two-spheres."""

from itertools import combinations, permutations, product
from math import gcd


def require(test, information):
    if not test:
        raise ValueError(information)


V = frozenset(range(5))
E = [frozenset({i, (i + 1) % 5}) for i in V]
D = [frozenset({(i - 1) % 5, (i + 1) % 5}) for i in V]
small = [frozenset(x) for r in (1, 2) for x in combinations(V, r)]


def palettes():
    square = [frozenset({i, (i + 1) % 4}) for i in range(4)]
    for cycle in (E, square):
        possible = {p for p in small if all(not p <= edge for edge in cycle)}
        if cycle == E:
            require(possible == set(D), possible)
        else:
            expected = [frozenset({0, 2}), frozenset({1, 3})]
            require({p for p in possible if 4 not in p} == set(expected), possible)
            for x, y in product(possible, repeat=2):
                if x.isdisjoint(y):
                    require(not (4 in x and 4 in y) and x != y, (x, y))

    # Each slice lies inside the complement of a diagonal. Its components
    # in the persistent graph have sizes one and two.
    profiles = set()
    for i in V:
        allowed = V - D[i]
        pair = allowed - {i}
        require(pair in E and all(i not in e for e in E if e <= allowed), allowed)
        profiles.update((pair, frozenset({i})))
    for line in profiles:
        covered = set().union(*(other for other in profiles if line & other))
        require(len(covered) <= 4, (line, covered))
    return len(profiles)


def signed_states():
    states = {}
    for signs in product((-1, 1), repeat=5):
        # Supports of the one-sided traces can only use vertices in these sets.
        plus = {i for i in V if signs[i - 1] == signs[i] == 1}
        minus = {i for i in V if signs[i - 1] == signs[i] == -1}
        if not plus or not minus:
            continue
        permitted = {i for i in V if D[i] & plus and D[i] & minus}
        require(len(plus) + len(minus) == 3 and len(permitted) == 2, signs)
        minority = plus if len(plus) == 1 else minus
        m, = minority
        require(permitted == {(m - 1) % 5, (m + 1) % 5}, signs)
        states[signs] = (m, signs[m], permitted)
    require(len(states) == 10, len(states))
    return states


def pentagon():
    states = signed_states()
    by_name = {v[:2]: s for s, v in states.items()}
    strings = [by_name[(2*j % 5, (-1)**j)] for j in range(10)]
    for i, s in enumerate(strings):
        m, b, _ = states[s]
        t = strings[(i + 1) % 10]
        require(states[t][:2] == ((m + 2) % 5, -b), (s, t))
        for j, w in enumerate(strings):
            d = sum(a != b for a, b in zip(s, w))
            require(d == min(abs(i-j), 10-abs(i-j)), (s, w))
    checked = 0
    for i, s in enumerate(strings):
        # A half-turn contains five individual changes, including ties.
        for changes in range(6):
            t = strings[(i + changes) % 10]
            m, _, first = states[s]
            n, _, second = states[t]
            for j, k in product(first, second):
                if D[j] & D[k]:
                    continue
                x = 1 if j == (m + 1) % 5 else -1
                y = 1 if k == (n + 1) % 5 else -1
                require(2*changes + y - x >= 4, (i, changes, j, k))
                checked += 1
    # cos(2 pi/5) < 1/3 iff 3 sqrt(5) < 7.
    require(3**2 * 5 < 7**2, "angle")
    return len(states), checked


def five_arcs():
    """Every closed walk has ten choices of initial edge and forces all labels."""
    walks = 0
    for path in product(D, repeat=5):
        successive = list(zip(path, path[1:] + path[:1]))
        if any(a & c for a, c in successive):
            continue
        walks += 1
        require(len(set(path)) == 5, path)
        require({V - (a | c) for a, c in successive} ==
                {frozenset((i,)) for i in V}, path)
    require(walks == 10, walks)
    return walks


def dodecahedron():
    """Coordinates in Z[phi], a + b phi represented by (a, b)."""
    def mul(x, y):
        a, b = x
        c, d = y
        return a*c+b*d, a*d+b*c+b*d

    def dot(x, y):
        return tuple(map(sum, zip(*(mul(a, b) for a, b in zip(x, y)))))

    def cycles(t):
        for j in range(3):
            yield t[j:] + t[:j]

    vertices = {tuple((s, 0) for s in signs)
                for signs in product((-1, 1), repeat=3)}
    normals = set()
    for s, t in product((-1, 1), repeat=2):
        vertices.update(cycles(((0, 0), (-s, s), (0, t))))
        normals.update(cycles(((0, 0), (s, 0), (-t, t))))
    require(len(vertices) == 20 and len(normals) == 12, "coordinates")
    require(all(dot(x, x) == (3, 0) for x in vertices), "unit after scaling")
    for v in normals:
        face = [x for x in vertices if dot(x, v) == (0, 1)]
        require(len(face) == 5, (v, face))
        for x in vertices:
            a, b = dot(x, v)
            # The supporting height is phi, with 3/2 < phi < 5/3.
            require((a, b) == (0, 1) or
                    (2*a+3*(b-1) < 0 and 3*a+5*(b-1) < 0), (v, x))
        pairs = [dot(x, y) for x, y in combinations(face, 2)]
        require(pairs.count((1, 0)) == pairs.count((-1, 2)) == 5, (v, pairs))
    root5 = (-1, 2)
    require(mul(root5, root5) == (5, 0), root5)
    # (sqrt(5) + 1)(sqrt(5) - 1) = 4 gives both step identities.
    require(mul((0, 2), (-2, 2)) == (4, 0), "opposite circle")
    return len(normals)


def obtuse():
    """Test the discrete constraints after the geometric strip arguments."""
    for n in (2, 4, 6):
        for m in range(n):
            require(not (n < 4*m < 2*n and gcd(m, n) == 1), (m, n))

    orders = surviving = orientations = 0
    for pairs in permutations(D):
        orders += 1

        def joined(i, j):
            return pairs[i % 5].isdisjoint(pairs[j % 5])

        # All five pairs occur, and the step graph must be the
        # disjointness graph.  Each length is strictly below the step.
        if any(joined(i, i+1) and
               not (joined(i-1, i+1) and joined(i, i+2)) for i in range(5)):
            continue
        surviving += 1
        require(all(not joined(i, i+1) for i in range(5)), pairs)
        for choices in product((0, 1), repeat=5):
            # A consistent plus side would give the same sign to
            # every occurrence of each label.
            plus = {sorted(p)[j] for p, j in zip(pairs, choices)}
            minus = {sorted(p)[1-j] for p, j in zip(pairs, choices)}
            require(plus & minus, (pairs, choices))
            orientations += 1
    require((orders, surviving, orientations) == (120, 10, 320), orders)

    # The first two states are diagonals, 2 denotes the spare label.
    # Each transition between different diagonals costs two edges.
    square = {frozenset((i, (i+1) % 4)) for i in range(4)}
    for a, b in product((0, 2), (1, 3)):
        plus = {a, b}
        minus = set(range(4)) - plus
        require(sum(bool(e & plus and e & minus) for e in square) == 2, plus)

    counts = []
    for n in (3, 4):
        words = [w for w in product(range(3), repeat=n)
                 if len(set(w)) == 3 and all(w[i] != w[i-1] for i in range(n))]
        possible = []
        for w in words:
            cost = n + sum(2 not in (w[i], w[i-1]) for i in range(n))
            if cost <= 4:
                possible.append(w)
                require(n == 3 or w.count(2) == 2, w)
        counts.append((len(words), len(possible)))
    require(counts == [(6, 6), (12, 4)], counts)
    return orders, orientations, sum(m for m, _ in counts)


if __name__ == "__main__":
    n = palettes()
    count, transitions = pentagon()
    print(f"Checked {n} line profiles, {count} sign patterns, "
          f"{count**2} Hamming distances and {transitions} disjoint transitions.")
    print(f"Checked {five_arcs()} ordered walks on five arcs and "
          f"all {dodecahedron()} dodecahedral faces.")
    orders, choices, words = obtuse()
    print(f"Checked {orders} pentagon orders, {choices} side assignments "
          f"and {words} square words for obtuse steps.")
