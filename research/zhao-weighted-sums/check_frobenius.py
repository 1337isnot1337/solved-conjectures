"""Compare full centered moment fibers with orthogonal orbits in small fields."""

from itertools import product


def check(p, cubic=False):
    # For the cubic case use T^3 - 2 over F_7. No field package is required.
    if cubic:
        assert all(x**3 % p != 2 for x in range(p))
    dim = 3 if cubic else 1
    vectors = list(product(range(p), repeat=dim))
    q = len(vectors)

    def add(x, a, y, b):
        return tuple((x[i]*a + y[i]*b) % p for i in range(dim))

    def mul(x, y):
        if dim == 1:
            return (x[0]*y[0] % p,)
        a, b, c = x
        r, s, t = y
        return ((a*r + 2*(b*t+c*s)) % p, (a*s+b*r+2*c*t) % p, (a*t+b*s+c*r) % p)

    def power(t, n):
        z = (1,) + (0,)*(dim-1)
        for _ in range(n):
            z = mul(z, t)
        return z

    # No use of the centered moment identities in forming the fibers.
    moments = {t: t + power(t, 2) + power(t, p+1) for t in vectors}
    scaled = {(t, w): tuple(w*i % p for i in moments[t]) for t in vectors for w in (1, 2, 3)}
    fibers = {}
    for a, b in product(vectors, repeat=2):
        x, y, z = add(a, 1, b, 2), add(a, 1, b, -1), add(a, -1, b, 0)
        checks = tuple((i+j+k) % p for i, j, k in zip(scaled[x, 1], scaled[y, 2], scaled[z, 3]))
        fibers.setdefault(checks, set()).add((a, b))

    matrices = [(r, s, t, u) for r, s, t, u in product(range(p), repeat=4)
                if (r*r + t*t) % p == (s*s + u*u) % p == 1 and (r*s+t*u) % p == 0]
    assert len(matrices) == 2*(p+1)
    for fiber in fibers.values():
        a, b = next(iter(fiber))
        assert fiber == {(add(a, r, b, s), add(a, t, b, u)) for r, s, t, u in matrices}
    print(f"p={p}, dimension={dim}, centered pairs={q*q}, fibers={len(fibers)}, matrices={len(matrices)}")


if __name__ == "__main__":
    for prime in [7, 11, 19]:
        check(prime)
    check(7, cubic=True)
