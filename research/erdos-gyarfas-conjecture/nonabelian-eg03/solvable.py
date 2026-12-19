"""Exact path and polynomial checks for SOLVABLE.md. Python 3.12, SymPy 1.12."""

from functools import cache, reduce
from itertools import combinations, combinations_with_replacement
import json
from math import gcd, prod
from pathlib import Path

import sympy as sp

from verify import central_cases, small_abelian, theta


DATA = json.loads(Path(__file__).with_name("affine.json").read_text(encoding="utf8"))
WORDS = [row.split() for row in DATA["words"]]
Z = sp.Symbol("z")


def elementary_cases():
    central_cases()
    small_abelian()
    theta(("y1xyx1y1", "1y1xyxyx", "xy1yxy1y"), (0, 0),
          lambda u, c, s: ((u[0] + s * (c == "x")) % 5, (u[1] + s * (c == "y")) % 5))

    # x^i y^j c^k, with both y and c involutions and yx=xyc.
    def move(u, port, sign):
        i, j, k = u
        return (i + sign, j, k ^ j) if port == "x" else (i, j ^ (port == "y"), k)

    def eight(u, port, sign):
        i, j, k = move((*u, 0), port, sign)
        return (i + 4*k) % 8, j

    theta(("y1xy1x1x", "1xyxy1x1", "x1y1x1xy"), (0, 0), eight)
    points = theta(("y1xy1x1xyx1x1x1x", "1xyxyx1xyxyxy1x1", "x1yx1xyx1xyxyx1y"), (0, 0, 0), move)
    assert all(-6 <= i <= 1 for side, (i, j, k) in points)

    # D_6, x and y reflections, multiply in C3 semidirect C2.
    def dihedral(u, port, sign):
        i, j = u
        return (i + (-1)**j * (port == "y")) % 3, j ^ (port != "1")

    theta(("x1yx", "yxy1", "1yxy"), (0, 0), dihedral)
    print("Prime-power and D6 words checked")


def ladder(start, arms, values, p=0):
    """Collect coefficient differences at identical ladder vertices."""
    m = len(arms[0])
    assert len(arms) == 3 and m in (8, 16)
    zero = (0,) * len(values[0])
    points = [(start, 0, zero)]
    ends = []
    for w in arms:
        assert len(w) == m
        j, rail, u = points[0]
        for r, port in enumerate(w):
            assert port in "+-|"
            if port == "|":
                rail ^= 1
            else:
                k = j + (1 if port == "+" else -1)
                assert 0 <= k <= len(values)
                if rail:
                    u = tuple(a + (k-j)*b for a, b in zip(u, values[min(j, k)]))
                    if p:
                        u = tuple(a % p for a in u)
                j = k
            if r < m-1:
                points.append((j, rail, u))
        ends.append((j, rail, u))
    assert len(set(ends)) == 1
    points.append(ends[0])
    assert len(set(points)) == 3*m-1
    return {tuple(a-b for a, b in zip(u, v))
            for (i, s, u), (j, t, v) in combinations(points, 2) if i == j and s == t}


def ladder_cases():
    def content(guards):
        return {gcd(*g) for g in guards}

    a, b, c = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    g = ladder(1, ("-|+++|--|-|+|-|+", "+|--|+|++|--|+|-", "|-|+|+|-|++|-|-|"), [a, b, c])
    assert content(g) <= {1, 2}
    ladder(1, ("-|+|++|---|+|+|-", "+|--|++|+|-|--|+", "|+|--|+++|---|+|"), [a, b, c], 2)
    # Substitute b = lambda*(a+c), p>=5.
    assert all(abs(x-z) < 5 and abs(y) < 5 and abs(x) < 5 for x, y, z in g)
    assert all(x != z or y == 0 or x == 0 or x == y or 2*x == y for x, y, z in g)
    u, v, o = (1, 0), (0, 1), (0, 0)
    g = ladder(1, ("-|++|-|+|-|-|++|", "+|+|--|+|+|-|-|+", "|-|+|-|+++|-|+|-"), [u, (-1, -1), v])
    assert content(g) <= {1, 2}
    g = ladder(1, ("-|++|+|--|-|+|+|", "+|-|-|+|-|++|+|-", "|+|--|+|-|+|-|++"),
               [(2, 0), (-1, -1), (0, 2)])
    assert content(g) <= {1, 2, 3, 4}
    ladder(1, ("-|++|+|---|+|-|+", "++|-|+|--|++|-|-", "|+|-|-|+|+|--|+|"), [u, (1, 1), v], 3)

    zero = (0, 0, 0)
    g = ladder(2, ("-|-|+|+|++|+|-|-", "+|++|--|---|++|+", "|+++|--|---|+++|"), [a, zero, b, zero, c])
    assert content(g) == {1}
    assert all(max(map(abs, d)) <= 1 for d in g)
    g = ladder(1, ("-|++++++", "++++++|-", "|+++|++|"), [u, o, v, o, (-1, 0), o, (0, -1)])
    assert content(g) == {1}

    g = ladder(3, ("-|--|+++", "+++|--|-", "|-|++|-|"), [u, v, u, v, u, v, u])
    assert {(abs(i), abs(j)) for i, j in g} <= {u, v, (1, 1)}
    assert all(i*j >= 0 for i, j in g)
    for s, start, words in [
        ((1, -1), 2, ("--|+|-|+|+|+|++|", "+|++|+|+|-|+|-|-", "|+++|---|+++|-|+")),
        ((1, 0), 3, ("-|--|+|-|++|--|+", "++|+|+|---|-|--|", "|-|+++++|----|--")),
        ((1, 0, -1, 0), 1, ("-|+|-|+++++++|-|", "+|+++|--|-|+++|+", "|-|+++++++|-|+|-")),
    ]:
        values = [(k,) for k in (s*4)[:7]]
        assert content(ladder(start, words, values)) <= {1, 2, 3}
        ladder(3, ("---|+|++", "+++|---|", "|+++|---"), values, 2)
        if s == (1, -1):
            ladder(3, ("---|+|+|", "+|+|-|--", "|---|+|+"), values, 3)
        elif s == (1, 0):
            ladder(3, ("--|++|--", "++|----|", "|-|-|-|+"), values, 3)
        else:
            ladder(3, ("--|-|+|+", "++|-|--|", "|--|++|-"), values, 3)
    print("Dihedral ladder paths checked")


def lattice_cases():
    origin = (0, 0)
    keys = {(0, 0)} | {(m-j, j) for m in (4, 5, 6) for j in range(m//2+1)}
    for a, b in sorted(keys):
        def reduce(u):
            i, j = u
            q = i // a if a else 0
            return i-a*q, j-b*q

        def move(u, port, sign):
            i, j = u
            return i+sign*(port == "x"), j+sign*(port == "y")

        w = DATA["lattice"][f"{a} {b}"].split()
        theta(w, origin, lambda u, port, sign: reduce(move(u, port, sign)))
        # Use unreduced integer coordinates for the determinant bound.
        paths = []
        for word in w:
            path = [(0, origin)]
            for i, c in enumerate(word):
                path.append(((i+1) % 2, move(path[-1][1], c, (-1)**i)))
            paths.append(path)
        vertices = paths[0] + paths[1][1:-1] + paths[2][1:-1]
        for (s, (i, j)), (t, (h, k)) in combinations(vertices, 2):
            if s != t:
                continue
            u, v = i-h, j-k
            if a:
                assert abs(a*v-b*u) <= 18
            else:
                assert 1 <= max(abs(u), abs(v), abs(u+v)) <= 6
    print("Plane and ten strip charts checked")


def canonical(n, i, j):
    ports = (0, i, j)
    return n, *min(tuple(sorted(k*(x-t) % n for x in ports))
                   for t in ports for k in range(1, n) if gcd(k, n) == 1)


def check_markings():
    required = {canonical(n, i, j)
                for n in range(3, 25)
                for i, j in combinations_with_replacement(range(n), 2)
                if gcd(n, i, j) == 1}
    supplied = set()
    for label, row in DATA["cyclic"].items():
        n, i, j = map(int, label.split())
        assert len({0, i % n, j % n}) == 3
        theta(row.split(), 0, lambda r, c, s: (r+s*{"1": 0, "x": i, "y": j}[c]) % n)
        supplied.add(canonical(n, i, j))
    for label in DATA["small"]:
        n, s = map(int, label.split())
        supplied.add(canonical(n, 1, s))
    assert supplied == required
    print(f"Covered {len(required)} cyclic markings up to translation, permutation and scaling")


@cache
def polynomial(coeff):
    return sp.Poly.from_list(list(reversed(coeff)), Z, domain=sp.ZZ)


@cache
def phi(n):
    return sp.Poly(sp.cyclotomic_poly(n, Z), Z, domain=sp.ZZ)


@cache
def norm(n, coeff):
    return abs(int(phi(n).resultant(polynomial(coeff))))


def small_paths(n, s, modulus, p, ids):
    # Compute all powers of a root of modulus, characteristic zero or p.
    d = modulus.degree()
    f = list(reversed(list(map(int, modulus.all_coeffs()))))
    assert f[-1] == 1
    one = (1,) + (0,)*(d-1)
    v = one
    powers = []
    for _ in range(n):
        powers.append(v)
        v = tuple(a-v[-1]*b for a, b in zip((0,) + v[:-1], f))
        if p:
            v = tuple(t % p for t in v)
    assert v == one

    def move(state, port, sign):
        i, a = state
        j = (i+sign*{"1": 0, "x": 1, "y": s}[port]) % n
        if port == "y":
            b = powers[i if sign > 0 else j]
            a = tuple(u + sign*v for u, v in zip(a, b))
            if p:
                a = tuple(u % p for u in a)
        return j, a

    common = 0
    for index in ids:
        try:
            pts = theta(WORDS[index], (0, (0,)*d), move)
        except AssertionError:
            if p:
                continue  # Alternative words in this characteristic.
            raise
        if p:
            return True
        bad = prod(norm(n, tuple(u-v for u, v in zip(a, b)))
                   for (t, (i, a)), (h, (j, b)) in combinations(pts, 2)
                   if t == h and i == j)
        assert bad
        common = gcd(common, bad)
    if p:
        return False
    assert common > 0
    while gcd(n, common) > 1:
        common //= gcd(n, common)
    return common


def small_fields():
    requests = set()
    factors = 0
    for key, ids in DATA["small"].items():
        n, s = map(int, key.split())
        common = small_paths(n, s, phi(n), 0, ids)
        for p in sp.factorint(common):
            label = f"{n} {s} {p}"
            requests.add(label)
            candidates = DATA["exceptional"][label]
            modp = sp.Poly(phi(n).as_expr(), Z, modulus=p)
            unit, fs = modp.factor_list()
            assert unit == 1 and prod((g**e for g, e in fs), start=modp.one) == modp
            for g, _ in fs:
                assert small_paths(n, s, g, p, candidates), (label, g)
                factors += 1
    assert requests == set(DATA["exceptional"])
    print(f"Checked {len(DATA['small'])} affine markings, {len(requests)} exceptional "
          f"marking/prime pairs and {factors} factors")


@cache
def retain(g):
    f = sp.Poly(g, Z, domain=sp.ZZ)
    assert not f.is_zero
    content, factors = f.factor_list()
    assert prod((u**m for u, m in factors), start=f.one).mul_ground(content) == f
    out = {sp.Poly(abs(content), Z)} if abs(content) > 1 else set()
    for h, _ in factors:
        if h.as_expr() != Z and h not in {phi(n) for n in range(1, 25)}:
            out.add(h)
    return out


def symbolic(case, words):
    # phase (i,j) represents z^i eta^j. The second translation coordinate
    # is the coefficient of eta in the primitive-cube-root case.
    r = max(1, -case)
    units = {1: [(1, 0)], 2: [(1, 0), (-1, 0)], 3: [(1, 0), (0, 1), (-1, -1)]}[r]

    def move(state, port, sign):
        i, j, a, b = state
        if port == "1":
            return state
        if port == "x":
            return i+sign, j, a, b
        k, l = i + sign*max(0, case), (j + sign) % r
        f, g = units[j if sign == 1 else l]
        z = sign*Z**(i if sign == 1 else k)
        return k, l, a + f*z, b + g*z

    pts = theta(words, (0, 0, 0, 0), move)
    guards = set()
    for (side, (i, j, a, b)), (other, (k, l, c, d)) in combinations(pts, 2):
        if side != other:
            continue
        assert r*abs(i-k) <= 24
        if (i, j) != (k, l):
            continue
        u, v = a-c, b-d
        f = u*u - u*v + v*v if r == 3 else u
        # Clear Laurent powers. The primitive root is nonzero.
        guards.update(retain(sp.expand(f*Z**64)))
    return guards


@cache
def absolute_resultant(f, g):
    return abs(int(f.resultant(g)))


def check_large():
    assert set(DATA["large"]) == {"0", "2", "3", "-2", "-3"}
    for key, ids in DATA["large"].items():
        case = int(key)
        sets = [symbolic(case, WORDS[index]) for index in ids]
        primes = set()
        for f in sets[0]:
            assert f.degree() > 0 and len(sets) > 1
            bound = gcd(*(prod(absolute_resultant(f, g) for g in s) for s in sets[1:]))
            assert bound > 0
            primes.update(sp.factorint(bound))
        primes.discard(-case)  # A characteristic dividing the phase order is impossible.
        for p in primes:
            products = [sp.Poly(prod(g.as_expr() for g in s), Z, modulus=p) for s in sets]
            h = reduce(sp.gcd, products)
            assert not h.is_zero
            for k in range(1, 25):
                period = sp.Poly(Z**k-1, Z, modulus=p)
                while (u := sp.gcd(h, period)).degree() > 0:
                    h = h.exquo(u)
            assert h.degree() == 0, (case, p, h)
        print(f"Family {key}, residual factors {[len(s) for s in sets]}, "
              f"characteristics {sorted(primes)}")


if __name__ == "__main__":
    elementary_cases()
    ladder_cases()
    lattice_cases()
    check_markings()
    small_fields()
    check_large()
