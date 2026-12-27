"""Verify the two projection bounds by positive coefficients on cones."""

from itertools import combinations, product


rows = [(x, y, z) for z in (1, -1) for x, y in ((1, 0), (0, 1), (-1, -1))]
triples = list(combinations(range(6), 3))
bounds = [(set(s), 5, 3) for s in combinations(range(6), 2)]
bounds += [(set(s), 9, 4) for s in triples]


def volume_squared(indices):
    (a, b, c), (d, e, f), (g, h, i) = [rows[j] for j in indices]
    return (a * (e * i - f * h) + b * (f * g - d * i) + c * (d * h - e * g)) ** 2


def linear(row, v):
    return sum(x * y for x, y in zip(row, v))


def bilinear(row, a, b):
    return (4 * (a[0]*b[0] + a[1]*b[1] + (a[0]+a[1])*(b[0]+b[1]))
            + 3 * a[2]*b[2] - 2 * linear(row, a) * linear(row, b))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def children(rays):
    a, b, c = rays
    ab, ac, bc = add(a, b), add(a, c), add(b, c)
    return ((add(a, a), ab, ac), (ab, add(b, b), bc),
            (ac, bc, add(c, c)), (ab, ac, bc))


def coefficients(rays):
    # Encode exponents of three variables as digits in base seven.
    forms = []
    for row in rows:
        form = {}
        for i, j in product(range(3), repeat=2):
            k = 7 ** i + 7 ** j
            form[k] = form.get(k, 0) + bilinear(row, rays[i], rays[j])
        forms.append(form)
    polynomials = []
    for t in triples:
        poly = {0: volume_squared(t)}
        for i in range(6):
            if i in t:
                continue
            nxt = {}
            for a, x in poly.items():
                for b, y in forms[i].items():
                    nxt[a + b] = nxt.get(a + b, 0) + x * y
            poly = nxt
        assert len(poly) == 28
        polynomials.append([poly[k] for k in sorted(poly)])
    return list(zip(*polynomials))


def verify(rays, tests, depth=0):
    coefs = coefficients(rays)
    retry = []
    for label, weights in tests:
        vals = [sum(x * y for x, y in zip(c, weights)) for c in coefs]
        if min(vals) <= 0:
            if min(vals[0], vals[-1], vals[6]) <= 0 or depth == 9:
                raise ValueError((rays, label, depth, vals))
            retry.append((label, weights))
    if not retry:
        return 1, depth
    parts = [verify(c, retry, depth + 1) for c in children(rays)]
    return sum(n for n, _ in parts), max(d for _, d in parts)


if __name__ == "__main__":
    assert {volume_squared(t) for t in triples} == {1, 4, 9}
    tests = [(s, [b - d * len(s.intersection(t)) for t in triples])
             for s, b, d in bounds]
    for p, q in product((1, -1), repeat=2):
        rays = ((p, 0, 0), (0, q, 0), (0, 0, 1))
        print(p, q, "cones and maximum depth", verify(rays, tests))
