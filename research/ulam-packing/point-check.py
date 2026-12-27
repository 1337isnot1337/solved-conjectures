"""Check the leverage inequality on the six-contact frame by integer arithmetic."""
from itertools import combinations

ids = tuple(range(6))
rows = [(a, b, c) for c in (1, -1) for a, b in ((1, 0), (0, 1), (-1, -1))]
pairs = list(combinations(ids, 2))
triples = list(combinations(ids, 3))
axis = (2, -1, 4)
outer = [(2, -1, 0), (1, 0, 0), (1, 0, 2), (1, 0, 6), (0, 0, 4)]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    x, y, z = a
    p, q, r = b
    return (y * r - z * q, z * p - x * r, x * q - y * p)


def metric(a):
    x, y, z = a
    return (8*x + 4*y, 4*x + 8*y, 3*z)


# Coefficients indexed by the powers of the three cone coordinates in base 23.
def inc(p, q, m=1):
    for key, x in q.items():
        p[key] = p.get(key, 0) + m * x


def total(seq):
    p = {}
    for q in seq:
        inc(p, q)
    return p


def product(*seq):
    p = {0: 1}
    for q in seq:
        r = {}
        for a, x in p.items():
            for b, y in q.items():
                r[a+b] = r.get(a+b, 0) + x*y
        p = r
    return p


def quadratic(rays, bilinear):
    pol = {}
    for i in range(3):
        for j in range(3):
            key = 23**i + 23**j
            pol[key] = pol.get(key, 0) + bilinear(rays[i], rays[j])
    return pol


def polynomials(rays):
    ll = [quadratic(rays, lambda a, b: dot(a, metric(b)) - 2*dot(row, a)*dot(row, b))
          for row in rows]
    hh = {}
    gg = {}
    for triple in triples:
        i, j, k = triple
        d = dot(cross(rows[i], rows[j]), rows[k])
        hh[triple] = product({0: d*d}, *(ll[m] for m in ids if m not in triple))
    for i, j in pairs:
        v = cross(rows[i], rows[j])
        x = quadratic(rays, lambda a, b: dot(v, metric(a))*dot(v, metric(b)))
        gg[i, j] = product(x, *(ll[m] for m in ids if m not in (i, j)))
    return hh, gg


def coefficients(rays):
    hh, gg = polynomials(rays)
    A, B = total(hh.values()), total(gg.values())
    den = product(A, A, B)
    polys = []
    for i in ids:
        h = total(p for j, p in hh.items() if i in j)
        g = total(p for j, p in gg.items() if i in j)
        p = product({0: 50}, den)
        inc(p, product(h, A, B), -50)
        inc(p, product(h, h, B), -50)
        inc(p, product(h, h, g), -49)
        polys.append(p)
    for i in range(23):
        for j in range(23-i):
            k = 22-i-j
            key = i+23*j+23**2*k
            val = den.get(key, 0)
            terms = [p.get(key, 0) for p in polys]
            if i >= 21:
                assert val == 0 and not any(terms)
            else:
                yield val, sum(max(x, 0) for x in terms), (i, j, k)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    for i in range(4):
        rays = [axis, outer[i], outer[i+1]]
        count = 0
        for d, x, powers in coefficients(rays):
            # x/(50*d) < 1.94, which is strictly below two.
            assert x < 97*d, (i, powers)
            count += 1
        assert count == 273
        print("sector", i, "strict coefficient inequalities", count)
