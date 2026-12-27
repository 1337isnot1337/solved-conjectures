"""Checks the two explicit tournaments of Section 3. Usage: python3 check.py   (standard library only)"""
from fractions import Fraction
from itertools import combinations


def circulant(n, steps):
    return n, {(x, (x + s) % n) for x in range(n) for s in steps}


def squares(q):
    return {x * x % q for x in range(1, q)}


def has_property(q, k):
    """(*): for any k residues j there is i with all i - j nonzero squares. By translation one j may be 0."""
    sq, full = squares(q), (1 << q) - 1
    beats = [sum(1 << i for i in range(q) if (i - j) % q in sq) for j in range(q)]
    for rest in combinations(range(1, q), k - 1):
        common = beats[0] & full
        for j in rest:
            common &= beats[j]
        if not common:
            return False
    return True


def build(first, second, q):
    """Out-neighborhoods, as bit masks, of the tournament of Section 3. Vertices are (side, vertex, copy)."""
    sq, sides = squares(q), (first, second)
    vertices = [(s, v, i) for s in (0, 1) for v in range(sides[s][0]) for i in range(q)]

    def arc(x, y):
        if x[0] == y[0]:
            return x[2] < y[2] if x[1] == y[1] else (x[1], y[1]) in sides[x[0]][1]
        if x[0] == 0:
            return (x[2] - y[2]) % q in sq
        return (y[2] - x[2]) % q not in sq

    n = len(vertices)
    out = [sum(1 << y for y in range(n) if y != x and arc(vertices[x], vertices[y])) for x in range(n)]
    for x, y in combinations(range(n), 2):
        assert (out[x] >> y & 1) + (out[y] >> x & 1) == 1
    return vertices, out


def dominating_set_exists(out, k):
    """Exhaustive: some vertex of a dominating set must be, or beat, the first vertex not yet dominated."""
    n = len(out)
    closed = [out[x] | 1 << x for x in range(n)]
    full = (1 << n) - 1
    dominators = [[x for x in range(n) if closed[x] >> v & 1] for v in range(n)]

    def search(covered, left):
        missing = full & ~covered
        if not missing:
            return True
        if not left:
            return False
        v = (missing & -missing).bit_length() - 1
        return any(search(covered | closed[x], left - 1) for x in dominators[v])

    return search(0, k)


def transitive(out, members):
    """A tournament is transitive if and only if its out-degrees are 0, 1, ..., size - 1."""
    mask = sum(1 << x for x in members)
    return sorted((out[x] & mask).bit_count() for x in members) == list(range(len(members)))


def cover_weight(vertices, out, covers):
    """covers[side] = (transitive vertex sets of the base tournament, weight of each)."""
    got, total = [Fraction(0)] * len(vertices), Fraction(0)
    for side in (0, 1):
        sets, weight = covers[side]
        for base in sets:
            members = [x for x, (s, v, _) in enumerate(vertices) if s == side and v in base]
            assert transitive(out, members)
            total += weight
            for x in members:
                got[x] += weight
    assert min(got) >= 1
    return total


C3, A3 = circulant(3, {1}), circulant(7, {1, 2, 4})
cover_c3 = ([{x, (x + 1) % 3} for x in range(3)], Fraction(1, 2))
cover_a3 = ([{x, (x + 1) % 7, (x + 2) % 7} for x in range(7)], Fraction(1, 3))

assert has_property(19, 3) and has_property(67, 4)
print("(*) holds for q = 19, k = 3 and for q = 67, k = 4")
v, out = build(C3, C3, 19)
print(len(v), "vertices, cover of weight", cover_weight(v, out, (cover_c3, cover_c3)),
      "| dominating set of size 3:", dominating_set_exists(out, 3), "| of size 4:", dominating_set_exists(out, 4))
v, out = build(C3, A3, 67)
print(len(v), "vertices, cover of weight", cover_weight(v, out, (cover_c3, cover_a3)),
      "| dominating set of size 5:", dominating_set_exists(out, 5))
