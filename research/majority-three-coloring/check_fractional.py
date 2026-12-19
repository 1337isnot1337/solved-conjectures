"""Exact arithmetic and finite checks for FRACTIONAL.md. Python 3.8+."""

from fractions import Fraction as F
from itertools import product
from math import comb

b = F(19, 45)
r = b * (1 - b)


def binomial_cdf(n, k):
    return sum(comb(n, i) * b**i * (1 - b)**(n - i) for i in range(min(k, n) + 1))


def lower(d, q):
    k = d // 2
    return b * ((1 - q) * binomial_cdf(d, k) + q * binomial_cdf(d - 1, k))


def bracket(j, q):
    return (1 - b) * (1 - 2*b) * (2*j + 1) + q * (2*r*(2*j + 1) - j - 1)


def arithmetic():
    for q in (0, F(1, 2)):
        assert bracket(2, q) > bracket(1, q) > 0
        assert (bracket(0, q) < 0) if q else (bracket(0, q) > 0)
        for j in range(12):
            delta = b**2 * comb(2*j, j) * r**j * bracket(j, q) / (j + 1)
            assert lower(2*j + 3, q) - lower(2*j + 1, q) == delta
            assert lower(2*j + 2, q) >= lower(2*j + 1, q)

    a = lower(3, 0)
    c = lower(3, F(1, 2))
    assert a == F(1066052, 4100625) and c == F(1244386, 4100625)
    assert r < a < c < b < F(1, 2)
    assert lower(2, 0) > a
    alpha = (c - r) / b**2
    assert alpha == F(676, 2025) and r + alpha*b*(b - c) >= a
    assert lower(15, 0) >= c
    deficit = {}
    for j in range(7):
        for t in range(j + 1):
            gain = sum(comb(j+s, j) * (1-b)**s for s in range(j-t+1))
            proposal = lower(2*j+1, 0) + b**(j+1) * (b-c) * gain
            if proposal < c:
                deficit[j, t] = c - proposal
    assert len(deficit) == 11 and max(deficit.values()) == deficit[2, 2]
    extra = F(57, 1000)
    q, p = (c-a)/extra, deficit[2, 2]/extra
    assert 0 < p <= q <= 1
    for (j, t), missing in deficit.items():
        n = 2*j + 1 - t
        if t == j:
            bounds = [q**n, p]
        else:
            assert t == j-1
            bounds = [q**n + n*q**(n-1)*(1-q), p + q**(n-1), 2*p]
        assert extra * (1-max(bounds)) >= missing
    print(len(deficit), "positive deficits, all correction inequalities passed")
    cost = (1+extra)/c
    assert cost == F(34674885, 9955088) < F(3484, 1000)
    assert 1/c == F(4100625, 1244386) < F(3296, 1000)
    print("general", cost, "cycle factor or tournament", 1/c)


def tournaments():
    c = lower(3, F(1, 2))
    assert F(1, 3) > c
    assert all(lower(d, 0) >= c for d in range(2, 15, 2))
    assert (2*b)**3 < F(2, 3)

    def failure(sizes, d):
        n = sum(sizes)
        return sum(
            F(k, n) * F(comb(d, i) * comb(n-1-d, k-1-i), comb(n-1, k-1))
            for k in sizes for i in range(d//2+1, k)
        )

    assert [failure([3, 2, 2], d) for d in (1, 3, 5)] == [F(5, 21), F(3, 35), 0]
    sizes = [4, 4, 3]
    assert [33*failure(sizes, d) for d in (1, 3, 5, 7, 9)] == [9, 5, 2, 0, 0]
    mono3, mono4 = (F(sum(comb(k, m) for k in sizes), comb(11, m)) for m in (3, 4))
    assert mono3 == F(3, 55) and mono4 == F(1, 165)
    assert 2*mono4 < mono3
    maxima = [0, 0, 0]
    for a, h, e in product(range(3), range(12), range(3)):
        if 2*h > 11-3*a+e:
            continue
        num = 22+3*a+h+2*e
        maxima[a] = max(maxima[a], num)
        if num >= 33:
            assert (a == 1 and h >= 4) or (a == 2 and h >= 1)
            saving = (h-1)*2*mono4 if a == 1 else mono3 + h*2*mono4
            assert F(num, 33) - saving < 1
    assert maxima == [32, 34, 35]
    print("tournament endpoint estimates and terminal components verified")


def triple(order, triangle):
    i, j, k = order
    near = b - F(1, 3) if triangle else b**2 / 4
    far = 3*b - 1 - 2*near
    law = {(i, j): near, (j, k): near, (i, k): far}
    assert all(0 <= w <= b**2 for w in law.values())
    for x in order:
        law[x,] = b - sum(w for pair, w in law.items() if x in pair)
    assert min(law.values()) >= 0 and sum(law.values()) == 1
    assert sum(w for group, w in law.items() if len(group) == 2) == 3*b - 1
    assert all(sum(w for group, w in law.items() if x in group) == b for x in order)
    return law


def small_cycles():
    # For triangles and 5-cycles test each rotation and every neighborhood
    # inside the cycle containing the prescribed successor, including chords.
    tested = 0
    for n in (3, 5):
        protection = [0] * n
        for rotation in range(n):
            order = [(rotation + i) % n for i in range(n)]
            law = triple(order[:3], n == 3)
            if n == 3:
                qs = [1 - (b - F(1, 3)) / b**2] * 3
            else:
                pair = {(order[3],): b, (order[4],): b, (): 1 - 2*b}
                law = {x + y: p*q for (x, p), (y, q) in product(law.items(), pair.items())}
                qs = [F(3, 4), F(3, 4), 0, 1, 0]
            assert sum(law.values()) == 1
            for v, q in zip(order, qs):
                protection[v] += q
                successor = (v + 1) % n
                rest = [x for x in range(n) if x not in (v, successor)]
                for mask in range(1 << len(rest)):
                    out = {successor} | {x for i, x in enumerate(rest) if mask >> i & 1}
                    kept = sum(w for s, w in law.items()
                               if v in s and 2 * len(out.intersection(s)) <= len(out))
                    assert kept >= lower(len(out), q)
                    tested += 1
        assert all(2*p >= n for p in protection)
    assert tested == 218
    print(tested, "rotation, vertex and neighborhood cases")


def strict_tails(limit):
    # Enumerate count profiles in a common denominator (8100 per block).
    # The profile of a pair with joint mass w is fixed by that mass and b.
    base = 8100
    unit = int(base * b)
    assert F(unit, base) == b
    shapes = [(base - unit, unit), (0, 2*base - 3*unit, 3*unit - base, 0)]
    for joint in (0, 361, 720, 1438):
        shapes.append((base - 2*unit + joint, 2*(unit - joint), joint))
    # Precompute the numerators of the binomial reference tails.
    tails = {}
    for n in range(limit + 1):
        mass = 0
        for k in range(n, n//2, -1):
            mass += comb(n, k) * 19**k * 26**(n-k)
            tails[n, k] = mass

    def visit(first, counts, denom):
        n = len(counts) - 1
        assert sum(counts) == denom
        mass = 0
        for k in range(n, n//2, -1):
            mass += counts[k]
            assert mass * 45**n <= tails[n, k] * denom
        profiles = 1
        for i in range(first, len(shapes)):
            shape = shapes[i]
            if n + len(shape) - 1 <= limit:
                new = [0] * (n + len(shape))
                for j, p in enumerate(counts):
                    for k, w in enumerate(shape):
                        new[j+k] += p*w
                profiles += visit(i, new, denom * base)
        return profiles

    print(visit(0, [1], 1), "block profiles through", limit, "positions")


def uniform_example():
    # Each digit is one vertex, in the order in EIGHT-THIRDS.md.
    vertices = set("01234567")
    out = dict(zip(sorted(vertices), map(set, ["137", "367", "4", "257", "3", "1", "0", "5"])))
    cover = list(map(set, ["023", "025", "012", "456", "147", "356", "147", "367"]))
    assert all(v not in out[v] and out[v] <= vertices for v in vertices)
    for start in vertices:
        reached = {start}
        for _ in vertices:
            reached = reached.union(*(out[v] for v in reached))
        assert reached == vertices
    for a, b0, c in ("016", "243"):
        assert b0 in out[a] and c in out[b0] and a in out[c]
    rest = vertices - {"1", "3"}
    while rest:
        sinks = {v for v in rest if not (out[v] & rest)}
        assert sinks
        rest -= sinks

    def safe(s):
        return all(2 * len(out[v] & s) <= len(out[v]) for v in s)

    assert len(cover) == 8 and all(safe(s) for s in cover)
    assert all(sum(v in s for s in cover) == 3 for v in vertices)
    stable = []
    for mask in range(256):
        s = {v for v in vertices if mask >> int(v) & 1}
        if safe(s):
            stable.append(s)
    assert len(stable) == 52 and max(map(len, stable)) == 3
    print("8 vertices, 52 safe sets, uniform dual and eight-slot cover verified")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    arithmetic()
    tournaments()
    small_cycles()
    strict_tails(24)
    uniform_example()
