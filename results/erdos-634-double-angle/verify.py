"""Expand and check double-angle counterexamples in integer coordinates."""

def add(p, q):
    return p[0] + q[0], p[1] + q[1]


def times(k, p):
    return k * p[0], k * p[1]


def diff(p, q):
    return p[0] - q[0], p[1] - q[1]


def area(p, q, r):
    x, y = diff(q, p)
    u, v = diff(r, p)
    return x * v - y * u


def norm(p, q, u, v):
    x, y = diff(p, q)
    return u * (x * x + y * y) + v * x * y


def edges(t):
    return zip(t, t[1:] + t[:1])


def sides(t, u, v):
    return sorted(norm(p, q, u, v) for p, q in edges(t))


def subdivide(p, q, r, n):
    x, y = diff(q, p)
    a, b = diff(r, p)
    if any(z % n for z in (x, y, a, b)):
        raise ValueError("Nonintegral subdivision")
    s, t = (x // n, y // n), (a // n, b // n)
    for i in range(n):
        for j in range(n - i):
            h = add(p, add(times(i, s), times(j, t)))
            f, g = add(h, s), add(h, t)
            yield h, f, g
            if i + j + 1 < n:
                yield g, f, add(f, t)


def grid(p, s, t, m, n):
    for i in range(m):
        for j in range(n):
            h = add(p, add(times(i, s), times(j, t)))
            f, g = add(h, s), add(h, t)
            yield h, f, g
            yield g, f, add(f, t)


def strips(p, s, t, m, n, b, c):
    # Width m*b + n*c in direction s. Common length b*c in direction t.
    yield list(grid(p, times(b, s), times(c, t), m, b))
    yield list(grid(add(p, times(m * b, s)), times(c, s), times(b, t), n, c))


def construction(u, v, q):
    a, b, c = u * u, v * v - u * u, u * v
    y, z = u * q, v * q
    # Coordinates in the proof multiplied by a. E, W, J have unit length.
    E, W, J = (a, 0), (0, a), (c, -a)
    O = (0, 0)
    M = times(-z * b, E)
    A = diff(M, times(b * c, W))
    S = times(b * c, J)
    B = add(S, times(b * c, E))
    Y = times(a * b, W)
    C = diff(Y, times(y * b, J))
    P = times(-a * a, E)
    Q = diff(P, times(b * c, W))
    R = add(Q, times(b * b, E))
    V = times(a * a, J)
    X = add(V, times(b * c, E))
    Z = times(a * y, W)
    L = diff(Z, times(y * b, J))
    large = (
        (O, P, R, a), (P, Q, R, b), (O, R, S, c),
        (O, V, Y, a), (V, X, Y, c), (O, Z, L, y), (O, L, M, z),
    )
    patches = [list(subdivide(*tri)) for tri in large]
    patches.extend(strips(A, E, W, z - c + a, b - c, b, c))
    patches.extend(strips(V, J, E, a, b - c, b, c))
    patches.append(list(grid(L, times(a, W), times(b, J), b - y, y)))
    return (A, B, C), patches


def disjoint(t, s):
    # Both triples are counterclockwise. A supporting edge is allowed to touch.
    return any(all(area(p, q, r) <= 0 for r in other)
               for tri, other in ((t, s), (s, t)) for p, q in edges(tri))


def verify(u, v, q):
    a, b, c = u * u, v * v - u * u, u * v
    g = v + u + q
    big, patches = construction(u, v, q)
    factor = u * a**2
    if sides(big, u, v) != [factor * (g * b * d)**2 for d in (u, u, v)]:
        raise ValueError("Wrong target")
    pieces = [tri for patch in patches for tri in patch]
    if len(pieces) != b * g**2:
        raise ValueError("Wrong number of tiles")
    boxes = []
    for i, tri in enumerate(pieces):
        if sides(tri, u, v) != sorted(factor * d**2 for d in (a, b, c)):
            raise ValueError(("Wrong shape", i))
        if min(area(p, q1, r) for p, q1 in edges(big) for r in tri) < 0:
            raise ValueError(("Outside", i))
        if area(*tri) < 0:
            tri = tri[::-1]
        x, y = zip(*tri)
        boxes.append((min(x), max(x), min(y), max(y), i, tri))
    boxes.sort()
    for k, (_, right, bottom, top, i, t) in enumerate(boxes):
        for j in range(k + 1, len(boxes)):
            left, _, low, high, idx, s = boxes[j]
            if left >= right:
                break
            if low < top and high > bottom and not disjoint(t, s):
                raise ValueError(("Overlapping interiors", i, idx))
    total = sum(abs(area(*t)) for t in pieces)
    if total != area(*big):
        raise ValueError("Area mismatch")
    print(f"u={u}, v={v}, g={g}. Checked {len(pieces)} tiles, determinant {total}.")


if __name__ == "__main__":
    verify(3, 5, 2)
    verify(4, 7, 2)
