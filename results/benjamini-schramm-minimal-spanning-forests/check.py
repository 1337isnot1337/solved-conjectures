"""Optional checks for PROOF.md: Farey tessellation, polygons, constants for a sample size M.
The proof does not depend on this file. Standard library only, runs in a few seconds."""
import collections
import math
import random


def norm(m):
    first = next(x for x in m if x)
    return m if first > 0 else tuple(-x for x in m)


def mul(a, b):
    return norm((a[0] * b[0] + a[1] * b[2], a[0] * b[1] + a[1] * b[3],
                 a[2] * b[0] + a[3] * b[2], a[2] * b[1] + a[3] * b[3]))


def cusp(a, c):
    return (a, c) if c > 0 or (c == 0 and a > 0) else (-a, -c)


ONE, SIGMA, GAMMA, GAMMA_INV = (1, 0, 0, 1), norm((0, -1, 1, 0)), (1, 1, 0, 1), (1, -1, 0, 1)
TAU = mul(SIGMA, GAMMA)
assert mul(SIGMA, SIGMA) == ONE and mul(TAU, mul(TAU, TAU)) == ONE and mul(SIGMA, TAU) == GAMMA


def tail(h):
    return cusp(h[0], h[2])


def head(h):
    return tail(mul(h, SIGMA))


def triangle(h):
    return frozenset([tail(h), head(h), head(mul(h, GAMMA))])


def farey(radius):
    ball, queue = {ONE: 0}, collections.deque([ONE])
    while queue:
        h = queue.popleft()
        if ball[h] < radius:
            for s in (SIGMA, GAMMA, GAMMA_INV):
                k = mul(h, s)
                if k not in ball:
                    ball[k] = ball[h] + 1
                    queue.append(k)
    parent = {}

    def find(x):
        while parent.setdefault(x, x) != x:
            x = parent[x]
        return x

    seen = {}
    for h in ball:
        a, b = tail(h), head(h)
        assert abs(a[0] * b[1] - a[1] * b[0]) == 1           # a Farey edge
        assert tail(mul(h, SIGMA)) == b and head(mul(h, SIGMA)) == a
        assert tail(mul(h, GAMMA)) == a                       # next edge at the same cusp
        assert (a, b) not in seen or seen[a, b] == h          # one element per oriented edge
        seen[a, b] = h
    for a, b in seen:
        if a < b:
            h = seen[a, b]
            t, u = triangle(h), triangle(mul(h, GAMMA_INV))   # the triangles on the two sides
            assert t != u and {a, b} <= t and {a, b} <= u
            x, y = find(t), find(u)
            assert x != y                                     # no cycle in the dual graph
            parent[x] = y
    return len(ball)


def neighbours(t):
    for a in t:
        for b in t:
            if a < b:
                c = next(x for x in t if x not in (a, b))
                options = [cusp(a[0] + b[0], a[1] + b[1]), cusp(a[0] - b[0], a[1] - b[1])]
                assert c in options
                other = options[1 - options.index(c)]
                yield frozenset([a, b]), frozenset([a, b, other])


def polygons(trials):
    rng = random.Random(1)
    for _ in range(trials):
        inside = {triangle(ONE)}
        for _ in range(rng.randint(0, 40)):
            t = rng.choice(sorted(inside, key=sorted))
            inside.add(rng.choice(sorted(neighbours(t), key=lambda x: sorted(x[1])))[1])
        exits = [e for t in inside for e, u in neighbours(t) if u not in inside]
        corners = set().union(*inside)
        assert len(exits) == len(inside) + 2 == len(corners)
        degree = collections.Counter(c for e in exits for c in e)
        assert set(degree) == corners and set(degree.values()) == {2}
        colour = {c: rng.randint(0, 2) for c in corners}      # clusters at the corners
        changes = sum(len({colour[c] for c in e}) == 2 for e in exits)
        assert changes != 1 and (changes == 0) == (len(set(colour.values())) == 1)


def constants(m):
    """Every inequality that is used for large M, evaluated for one value of M."""
    e, eps = math.e, 100 * m * 2.0 ** -m
    x = 7 * e * m * 2 ** (0.5 - m)
    ok = [x / (1 - x) <= eps]                                                       # (3.1)
    ok.append(2 ** (0.5 - m) * (1 + eps) <= eps)                                    # Lemma 1(a)
    ok.append(7 * e * m * eps < 1)                                                  # Lemma 1(b)
    ok.append(7 * e * m * (2 / 3) ** (2 * m) < 0.1)                                 # Lemma 4(d)
    ok.append(2 * (0.41 + 2 * eps) < 1)
    for p in (0.5, 0.55, 0.6):
        r = 1 - p + eps
        for q in range(1, 7):
            ratio = r * (1 + eps * r ** -q) ** (1 / q)
            ok.append(2 * ratio / (1 - ratio) <= 2.2)                               # Lemma 7
    tail_sum = sum(2 * 0.6 ** (l - 1) / 0.8 ** l for l in range(2, 400))
    ok.append(0.5 + 6 * eps <= 0.6 and eps * (7 * m / 0.8 + tail_sum) <= 0.5)       # Lemma 8
    ok.append(0.4 ** 3 * (1 - 11 * math.sqrt(24 * eps)) >= 0.03)                    # Lemma 9
    y = 7 * e * m * 2.0 ** (1 - 2 * m)
    ok.append(sum(704 * n ** 6 * y ** n for n in range(1, 60)) <= 0.001)            # Lemma 11
    return all(ok)


if __name__ == "__main__":
    print("Farey tessellation:", farey(12), "group elements, dual graph has no cycle")
    polygons(400)
    print("400 random polygons: exits = triangles + 2 = corners, never exactly one colour change")
    good = [m for m in range(5, 200) if constants(m)]
    assert good and good == list(range(good[0], 200))
    print("numerical inequalities hold for every tested M from", good[0], "to 199")
    print("(the uniqueness step in Lemma 1(c) uses a domination theorem and is not evaluated)")
