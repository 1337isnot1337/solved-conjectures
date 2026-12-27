"""Check the two recursions on bounded samples, using exact integer arithmetic."""

from itertools import combinations, product


def pairing(p, r):
    x, y, z = p
    a, b, e = r
    return e - z + x * b - y * a


def base(p):
    return [(0, i, -i % p) for i in range(p)] + [(1, i, 1) for i in range(p)]


def check_binary():
    points = [(0, 0, 0)]
    for m, prime in [(2, 17), (4, 67), (8, 257)]:
        new = []
        for (u, v, w), (a, b, c) in product(points, product(range(2), repeat=3)):
            z = int(bool(a or b)) + 2 * c + 2 * (b * u - a * v) + 4 * w
            new.append((a + 2 * u, b + 2 * v, z))
        points = new
        assert len(set(points)) == len(points) == m ** 3
        assert all(0 <= x < m and 0 <= y < m and 3 * abs(z) <= 4 * m * m
                   for x, y, z in points)
        peak = 0
        for p, r in combinations(points, 2):
            d = abs(pairing(p, r))
            assert d % prime and d < 4 * m ** 2 <= prime
            peak = max(d, peak)
        print("dyadic side, points, peak pairing", m, len(points), peak)


def polynomials(p, h):
    if h == 0:
        return [((), (), ())]
    if h == 1:
        return [((a,), (b,), (e,)) for a, b, e in base(p)]
    result = []
    for (a, b, e), c, (u, v, w) in product(base(p), range(p), polynomials(p, h-2)):
        x, y = (a,) + u, (b,) + v
        z = [e, c, *w]
        for j, (s, t) in enumerate(zip(u, v), 1):
            z[j] = (z[j] + b * s - a * t) % p
        result.append((x, y, tuple(z)))
    return result


def check_extension(p, h):
    points = polynomials(p, h)
    size = (2 * p ** 2) ** (h // 2) * (2 * p) ** (h % 2)
    assert len(set(points)) == len(points) == size
    assert all(len(x) == len(y) == (h + 1) // 2 and len(z) == h
               for x, y, z in points)
    for (x, y, z), (a, b, e) in combinations(points, 2):
        coeff = [s - t for s, t in zip(e, z)]
        for i in range(len(x)):
            for j in range(len(a)):
                coeff[i+j] += x[i]*b[j] - y[i]*a[j]
        assert any(c % p for c in coeff)
    print("prime, degree, points", p, h, size)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep assertions enabled.")
    check_binary()
    for prime, max_degree in [(2, 5), (3, 3), (5, 2)]:
        for h in range(1, max_degree + 1):
            check_extension(prime, h)
