"""Exact cross-checks for the four-space proof, using only the standard library."""

from fractions import Fraction as Q
from itertools import combinations, product


def require(test, why):
    if not test:
        raise ValueError(why)


b = Q(1, 3)
p, v, w = (tuple(Q(i == j) for i in range(3)) for j in range(3))


def dot(x, y):
    return (1 - b) * sum(a * c for a, c in zip(x, y)) + b * sum(x) * sum(y)


def linear(a, x, c, y):
    return tuple(a * s + c * t for s, t in zip(x, y))


def reflection(x, y):
    return linear(2 * b / (1 + dot(x, y)), linear(1, x, 1, y), -1, p)


def check_geometry():
    radius_squared = Q(3, 4)
    require(2 * radius_squared * (1 - b) == 1, "normalization")
    require((b - b**2) / (1 - b**2) == Q(1, 4), "step")
    for x, y in ((v, w), (w, v)):
        opposite = linear(2 * b, p, -1, y)
        require(dot(opposite, opposite) == 1 and dot(p, opposite) == b, "latitude")
        require(dot(x, opposite) == -Q(1, 9), "opposite dot product")
        f = reflection(x, y)
        g = reflection(x, opposite)
        for z, other in ((f, y), (g, opposite)):
            require(dot(z, z) == 1 and z != p, "other common neighbour")
            require(dot(z, x) == dot(z, other) == b, "two incident chords")
        require(dot(f, g) == b, "reflected chord")


def check_square():
    labels = range(5)
    edges = [frozenset((i, (i + 1) % 4)) for i in range(4)]
    diagonals = {frozenset((0, 2)), frozenset((1, 3))}
    states = {frozenset(t) for k in (1, 2) for t in combinations(labels, k)
              if not any(set(t) <= e for e in edges)}
    require({t for t in states if 4 not in t} == diagonals, "square states")
    require(all(4 in t for t in states - diagonals), "exceptional state")
    # Neither end of a diagonal-diagonal step can repeat at its antipode.
    # Nor can its antipode have the opposite diagonal (support exclusion).
    for a, c in product(states - diagonals, repeat=2):
        require(a & c, "two exceptional states intersect")
    for x, y, a, c in product(diagonals, diagonals, states, states):
        if x != y and not a.intersection(c):
            require(a in diagonals or c in diagonals, "forced antipodal diagonal")
    return len(states)


def check_pentagon():
    labels = range(5)
    d = {j: frozenset(((j - 1) % 5, (j + 1) % 5)) for j in labels}
    for i, j in product(labels, repeat=2):
        require(d[i].isdisjoint(d[j]) == ((i - j) % 5 in (1, 4)), "disjointness")
    count = 0
    for s in product((-1, 1), repeat=5):
        both = {a: {i for i in labels if s[i - 1] == s[i] == a} for a in (-1, 1)}
        if not all(both.values()):
            continue
        count += 1
        minority = -sum(s)
        require(len(both[minority]) == 1, "minority")
        m = next(iter(both[minority]))
        possible = {frozenset(t) for t in product(both[-1], both[1])}
        require(possible == {d[(m - 1) % 5], d[(m + 1) % 5]}, "choices")
    require(count == 10, "sign strings")
    allowed = 0
    for i, j, a, c in product(labels, labels, (-1, 1), (-1, 1)):
        if all(d[(i + s * a) % 5].isdisjoint(d[(j + s * c) % 5])
               for s in (-1, 1)):
            require(a == c, "step must preserve sign")
            allowed += 1
    return count, allowed


if __name__ == "__main__":
    check_geometry()
    n = check_square()
    m, k = check_pentagon()
    print(f"Checked both reflections, {n} square states, {m} pentagon sign strings "
          f"and {k} compatible ordered steps among 100 possibilities.")
