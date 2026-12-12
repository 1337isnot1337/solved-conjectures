"""Check the tangent triples, partner involutions and path parameters in routes.md."""

from itertools import combinations


def check(p):
    def normalize(v):
        c = pow(next(a for a in v if a % p), -1, p)
        return tuple(a * c % p for a in v)

    def dot(u, v):
        return (u[0]*v[1] + u[1]*v[0] + u[2]*v[2]) % p

    def meet(u, v):
        a, b, c = u
        d, e, f = v
        return normalize((c*d-a*f, b*f-c*e, a*e-b*d))

    A, B, W = map(normalize, ((0, 0, 1), (1, 0, 1), (0, -2, 1)))
    assert all(dot(u, v) and not dot(meet(u, v), meet(u, v))
               for u, v in combinations((A, B, W), 2))
    half = pow(2, -1, p)
    x = {s: normalize((s, 1, 0)) for s in range(p) if s}
    y = {s: normalize((-s, 1, -1)) for s in range(p) if s != half}
    z = {s: normalize((-s, 1, -2*s)) for s in range(p) if s not in (0, half)}
    z[None] = normalize((-1, 0, -2))

    def sigma(s):
        if s is None:
            return pow(4, -1, p)
        if (4*s-1) % p:
            return s * pow(4*s-1, -1, p) % p
        return None

    lines = [x, y, z]
    for r, line, partner in zip((A, B, W), lines,
                                (lambda s: -s % p, lambda s: (1-s) % p, sigma)):
        assert len(set(line.values())) == p-1
        for s, u in line.items():
            assert dot(u, u) and not dot(r, u)
            assert meet(r, u) == line[partner(s)]
            assert partner(partner(s)) == s and partner(s) != s
    for left, right in combinations(lines, 2):
        assert set(left.values()).isdisjoint(right.values())
        edges = {(s, t) for s, u in left.items() for t, v in right.items() if not dot(u, v)}
        assert all(s == t for s, t in edges if s in x and s in y and s in z)
        assert {(s, s) for s in range(p) if s not in (0, half)} <= edges
        if left is x and right is y:
            assert len(edges) == p-2
    for s in range(p):
        if s in (0, half):
            continue
        assert meet(x[s], y[s]) == z[s]
        assert sigma(s) not in {s, -s % p, (1-s) % p}
    return p-2


if __name__ == "__main__":
    primes = [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
              67, 71, 73, 79, 83, 89, 97]
    print(len(primes), "fields,", sum(map(check, primes)), "middle triangles")
