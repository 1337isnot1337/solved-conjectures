"""Recompute the small Coxeter profiles from the simple reflections.

Python 3.12 or later, standard library only, assertions enabled.
See ODD.md for the unrestricted dihedral arguments.
"""

from collections import Counter, deque

if not __debug__:
    raise RuntimeError("Assertions are required")


def orbit(rank, edges, order):
    """Return the even and odd profiles, including the identity at zero.

    The coordinates are pairings with the simple roots of norm sqrt(2).
    Pairs (a,b) encode a+b*x for a single x in each diagram. An edge of
    label m has off-diagonal Gram entry -2 cos(pi/m). For the exceptional
    edge this is -x, with x^2 = c+d*x.
    """
    extra = {m for i, j, m in edges if m != 3}
    assert len(extra) <= 1
    c, d = {3: (0, 0), 4: (2, 0), 5: (1, 1), 6: (3, 0)}[next(iter(extra), 3)]
    neighbors = [[] for _ in range(rank)]
    for i, j, m in edges:
        neighbors[i].append((j, m))
        neighbors[j].append((i, m))

    def reflect(v, i):
        a, b = v[i]
        u = list(v)
        u[i] = (-a, -b)
        for j, m in neighbors[i]:
            f, g = v[j]
            if m == 3:
                u[j] = (f + a, g + b)
            else:
                u[j] = (f + c * b, g + a + d * b)
        return tuple(u)

    # All simple pairings are strictly positive at the starting point.
    start = ((1, 0),) * rank
    todo = deque([start])
    path = {start: (None, None, 0)}
    count = Counter()
    while todo:
        v = todo.popleft()
        ell = path[v][2]
        # Follow the word backwards from v. Applied in that order to
        # start, the same simple reflections give the inverse image.
        u, z = v, start
        while u != start:
            u, i, _ = path[u]
            z = reflect(z, i)
        if z == v:
            count[ell] += 1
        for i in range(rank):
            w = reflect(v, i)
            if w not in path:
                path[w] = (v, i, ell + 1)
                todo.append(w)
                assert len(path) <= order
    assert len(path) == order
    return tuple([count[k] for k in range(h, max(count) + 1, 2)] for h in range(2))


def diagram(name):
    if name == "G2A1^3":
        return orbit(5, [(0, 1, 6)], 96)
    rank = int(name[1])
    order = {
        "A3": 24,
        "B3": 48,
        "H3": 120,
        "A4": 120,
        "B4": 384,
        "D4": 192,
        "F4": 1152,
        "H4": 14400,
        "A5": 720,
        "B5": 3840,
        "D5": 1920,
    }[name]
    if name[0] == "D":
        edges = [(0, 2, 3), (1, 2, 3)] + [(i - 1, i, 3) for i in range(3, rank)]
    else:
        labels = [3] * (rank - 1)
        if name[0] in "BH":
            labels[0] = 4 if name[0] == "B" else 5
        if name == "F4":
            labels[1] = 4
        edges = [(j, j + 1, m) for j, m in enumerate(labels)]
    return orbit(rank, edges, order)


def pad(a, k):
    return a[k] if 0 <= k < len(a) else 0


def plus(a, b):
    return [pad(a, j) + pad(b, j) for j in range(max(len(a), len(b)))]


def diff(a):
    return [pad(a, j) - pad(a, j - 1) for j in range(len(a) + 1)]


def unimodal(z):
    k = z.index(max(z))
    return all(z[i] <= z[i + 1] for i in range(k)) and all(
        z[i] >= z[i + 1] for i in range(k, len(z) - 1)
    )


def masks(e, o):
    u = diff(o)
    v = [2 * k for k in e]
    return plus(v, u), plus(u, [-k for k in v]), [-k for k in plus(e, [0] + e)]


def endpoints(z):
    return (
        max(i for i, a in enumerate(z) if a > 0),
        min(i for i, a in enumerate(z) if a < 0),
    )


# Values used in the proof. Zero at the end of A4 is padding.
PROFILES = {
    "A3": ([1, 1, 1, 1], [3, 2, 1]),
    "B3": ([1, 1, 2, 3, 3], [3, 3, 2, 1, 1]),
    "H3": ([1, 1, 1, 2, 2, 3, 3, 3], [3, 3, 3, 2, 2, 1, 1, 1]),
    "A4": ([1, 3, 4, 4, 3, 1], [4, 3, 2, 1, 0]),
    "B4": ([1, 3, 6, 7, 10, 7, 6, 3, 1], [4] * 8),
    "D4": ([1, 3, 3, 6, 3, 3, 1], [4] * 6),
    "F4": ([1, 3, 5, 8, 13, 11, 10, 11, 13, 8, 5, 3, 1], [4] * 12),
    "H4": (
        [
            1,
            3,
            5,
            7,
            9,
            11,
            14,
            18,
            18,
            18,
            19,
            21,
            23,
            25,
            23,
            22,
            23,
            25,
            23,
            21,
            19,
            18,
            18,
            18,
            14,
            11,
            9,
            7,
            5,
            3,
            1,
        ],
        [4] * 30,
    ),
    "A5": (None, [5, 5, 5, 5, 4, 3, 2, 1]),
    "B5": (None, [5, 6, 8, 11, 15, 17, 20, 21, 19, 15, 12, 6, 1]),
    "D5": (None, [5, 6, 7, 9, 11, 13, 11, 9, 6, 3]),
    "G2A1^3": ([1, 9, 8, 9, 5], [5, 9, 8, 9, 1]),
}

TABLES = {
    "A3": ([(1, 2), (2, 3), (3, 4)], [(0, 2), (1, 3), (2, 4)]),
    "B3": ([(2, 4)] + [(4, 5)] * 3 + [(4, 6)], [(4, 5)] * 5),
    "H3": ([(5, 4), (6, 7)] + [(7, 8)] * 5 + [(7, 9)], [(6, 8)] + [(7, 8)] * 7),
}


def mul(a, b):
    t = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            t[i + j] += x * y
    return t


def dihedral(m):
    return [1] + [2 * (i % 2) for i in range(1, m)] + [1]


def extra_tests():
    a = [1, 1]
    power = [1]
    for i in range(6):
        if i == 4:
            assert mul(power, dihedral(3))[1::2] == [6, 17, 8, 1]
        power = mul(power, a)
    assert power[1::2] == [6, 20, 6]
    total = 0
    for m in range(2, 42):
        r, u = divmod(m, 2)
        for n in range(m, 42):
            s, v = divmod(n, 2)
            product = mul(dihedral(m), dihedral(n))
            assert unimodal(product[1::2])
            actual = mul(product, a)[1::2]
            expected = [4] * (r + s) + [1 + 2 * u + 2 * v - u * v, u * v]
            expected[0] += 1
            expected[r] += 1 - 2 * u
            expected[s] += 1 - 2 * v
            expected = plus(expected, [0] + [4 * x for x in mul([1] * r, [1] * s)])
            assert plus(actual, [0] * len(expected)) == expected
            assert (not unimodal(actual)) == (u == v == 0 and s >= r + 2)
            total += 1
    print("Product checks passed", total)


def rank_three(name, e, o):
    a, b, c = masks(e, o)
    print("differences", name, a, b, c)
    assert b[0] == 1 and all(x < 0 for x in b[1:])
    assert all(x <= 0 for x in c)
    assert all(x > 0 for x in a[:-1])
    assert a[-1] == (1 if name == "A3" else -1)
    for which, p in enumerate((b, c)):
        table = []
        for s in range(1, len(a)):
            z = plus(a, [0] * s + p)
            u, v = endpoints(z)
            table.append((u, v))
            assert (u > v) == (name == "H3" and which == 0 and s == 1)
        assert table == TABLES[name][which]
        print(name, "odd" if which else "even", table)


def main():
    for name, (even, odd) in PROFILES.items():
        e, o = diagram(name)
        assert o == odd and (even is None or even == e)
        print(name, e, o)
        if name == "G2A1^3":
            assert o == [5, 9, 8, 9, 1]
            continue
        assert unimodal(o)
        if name[1] in "34":
            g = plus(e, o)
            assert unimodal(g) == (name not in ("F4", "H4"))
            print(name, "times A1", g)
        if name[1] == "3":
            rank_three(name, e, o)
    print("Orbit checks passed")
    extra_tests()


if __name__ == "__main__":
    main()
