"""Checks the two explicit tournaments of Section 3. Usage: python3 check.py   (standard library only)

Every check raises CheckFailed on a wrong value, also under python3 -O. The last lines run controls that must fail.
For 114 vertices the program searches all candidate dominating sets of size 3. For 670 vertices it finds a dominating
set of size 5 but does not search for one of size 4. There the lower bound is property (*) with the proof in Section 3."""
from fractions import Fraction
from itertools import combinations


class CheckFailed(Exception):
    pass


def require(value, expected, what):
    if value != expected:
        raise CheckFailed(f"{what}: got {value}, expected {expected}")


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
        require((out[x] >> y & 1) + (out[y] >> x & 1), 1, "arcs between two vertices")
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
            require(transitive(out, members), True, "transitive set in the cover")
            total += weight
            for x in members:
                got[x] += weight
    require(min(got) >= 1, True, "every vertex is covered with weight at least 1")
    return total


C3, A3 = circulant(3, {1}), circulant(7, {1, 2, 4})
COVER_C3 = ([{x, (x + 1) % 3} for x in range(3)], Fraction(1, 2))
COVER_A3 = ([{x, (x + 1) % 7, (x + 2) % 7} for x in range(7)], Fraction(1, 3))


def verify(first, second, covers, q, k, size, weight, dominating):
    """dominating maps a size to whether a dominating set of that size must exist."""
    require(has_property(q, k), True, f"(*) for q = {q}, k = {k}")
    vertices, out = build(first, second, q)
    require(len(vertices), size, "number of vertices")
    require(cover_weight(vertices, out, covers), weight, "weight of the cover")
    for m, expected in dominating.items():
        require(dominating_set_exists(out, m), expected, f"dominating set of size {m}")


SMALL = dict(first=C3, second=C3, covers=(COVER_C3, COVER_C3), q=19, k=3, size=114, weight=Fraction(3),
             dominating={3: False, 4: True})
LARGE = dict(first=C3, second=A3, covers=(COVER_C3, COVER_A3), q=67, k=4, size=670, weight=Fraction(23, 6),
             dominating={5: True})


def control(what, base, **wrong):
    try:
        verify(**{**base, **wrong})
    except CheckFailed as error:
        print(f"control rejected as it should be ({what}): {error}")
    else:
        raise CheckFailed(f"control was accepted: {what}")


if __name__ == "__main__":
    verify(**SMALL)
    print("114 vertices: (*) for q = 19, k = 3; cover of weight 3; no dominating set of size 3, one of size 4")
    verify(**LARGE)
    print("670 vertices: (*) for q = 67, k = 4; cover of weight 23/6; a dominating set of size 5 (size 4 not searched)")
    control("modulus without (*)", SMALL, q=11, size=66)
    control("wrong number of vertices", SMALL, size=115)
    control("wrong weight", SMALL, weight=Fraction(5, 2))
    control("cover that is too light", SMALL, covers=(COVER_C3, (COVER_C3[0], Fraction(1, 3))))
    control("set that is not transitive", SMALL, covers=(COVER_C3, ([{0, 1, 2}], Fraction(1))))
    control("dominating set of size 3", SMALL, dominating={3: True})
    control("no dominating set of size 4", SMALL, dominating={4: False})
    control("no dominating set of size 5", LARGE, dominating={5: False})
    print("all checks passed")
