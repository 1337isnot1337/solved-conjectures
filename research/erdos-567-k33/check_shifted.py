"""Finite checks for the shifted norm graph. Python 3.10 or later."""
from collections import Counter
from itertools import combinations, product


def check(q):
    zero = (0, 0, 0, 0)
    apex = (0, 0, 0, 1)
    char = [pow(i, (q - 1) // 2, q) for i in range(q)]
    char = [-1 if x == q - 1 else x for x in char]
    d = char.index(-1)

    def norm(x):
        return (x[0] ** 2 - d * x[1] ** 2) % q

    def dist(x, y):
        return norm((x[0] - y[0], x[1] - y[1]))

    def mul(x, y):
        return ((x[0]*y[0] + d*x[1]*y[1]) % q,
                (x[0]*y[1] + x[1]*y[0]) % q)

    def A(x, y):
        return (x[2]*y[3] + x[3]*y[2] - 2*x[0]*y[0] + 2*d*x[1]*y[1]) % q

    def B(x, y):
        return (A(x, y) + x[2]*y[2]) % q

    def canonical(x):
        scale = pow(next(u for u in x if u), -1, q)
        return tuple((u * scale) % q for u in x)

    field = list(product(range(q), repeat=2))
    points = [(*x, 1, norm(x)) for x in field] + [apex]
    indices = range(len(points))
    probed = Counter()

    # Full adjacency in the original coordinates, followed by the lift.
    vertices = [(x, a) for x in field for a in range(2, q-1)]
    lifts = [tuple(u * pow(a, -1, q) % q for u in (*x, 1, norm(x)))
             for x, a in vertices]
    rows = []
    for i, (x, a) in enumerate(vertices):
        bits = 0
        for j, (y, b) in enumerate(vertices):
            edge = dist(x, y) == (a*b-1) % q
            assert edge == (B(lifts[i], lifts[j]) == 1)
            if edge:
                bits |= 1 << j
        assert not bits & (1 << i)
        assert bits.bit_count() == (q-3)*(q+1)-q
        rows.append(bits)
    for x, y, z in combinations(rows, 3):
        assert (x & y & z).bit_count() <= 2
        probed["triples"] += 1

    # All noncentral hyperplanes, including singular T.
    bmat = [[B(x, y) for y in points] for x in points]
    central = set()
    for w in product(range(q), repeat=4):
        if w != zero:
            central.add(canonical(w))
        D = [A(w, x) for x in points]
        images = [tuple((x[h] + apex[h]*x[2] - w[h]*r) % q for h in range(4))
                  for x, r in zip(points, D)]
        F = [A(x, x) for x in images]
        good = [i for i in indices if F[i]]
        if not good:
            assert w[:3] == (0, 0, 0) and w[3] in (1, q-1)
            probed["exceptions"] += 1
            continue
        singular = (A(w, w) - w[2]**2) % q == 1
        u = (*w[:3], (w[3] - w[2]) % q)
        tangent = singular and not A(u, u)
        if singular:
            assert all((B(u, x) - r*A(u, w)) % q == 0
                       for x, r in zip(points, D))
        probed["isotropic kernel" if tangent else
               "other singular" if singular else "invertible"] += 1
        masks = {i: sum(1 << j for j in indices
                        if (bmat[i][j] - D[i]*D[j]) % q == 0)
                 for i in good}
        assert all(mask.bit_count() == q+1 for mask in masks.values())
        for i, j in combinations(good, 2):
            count = (masks[i] & masks[j]).bit_count()
            if tangent:
                assert count <= 2 and A(images[i], u) == A(images[j], u) == 0
            if count == q+1:
                assert canonical(images[i]) == canonical(images[j])
            else:
                det = (F[i]*F[j] - A(images[i], images[j])**2) % q
                assert count == 1 + char[-d]*char[det]
                probed["codegrees"] += 1
    assert probed["exceptions"] == 2
    assert probed["other singular"] and probed["isotropic kernel"]

    # Reflection sections use arbitrary representatives, so the nonzero
    # character entries should be +1 after a change of row and column signs.
    for n in central:
        conic = [x for x in points if not A(n, x)]
        if not A(n, n):
            assert len(conic) == 1
            continue
        assert len(conic) == q+1
        if (n[2]**2 - 2*A(n, n)) % q:
            continue
        probed["reflections"] += 1
        signs = {conic[0]: 1}
        for x in conic:
            for y in conic:
                k = char[B(x, y)]
                if x in signs and k:
                    signs.setdefault(y, k * signs[x])
        assert len(signs) == q+1
        for x in conic:
            assert sum(B(x, y) == 0 for y in conic) == 1
            assert all(not B(x, y) or char[B(x, y)] == signs[x]*signs[y]
                       for y in conic)
    assert probed["reflections"]

    # The opposite square class. Translation handles every other center.
    c = -d % q
    h = next(x for x in field if (4*norm(x)-c) % q == 0)
    circle = [x for x in field if norm(x) == 1]
    squares = {mul(x, x) for x in circle}
    for k in (-1, 1):
        subset = [(mul(h, x), a) for x in circle for a in range(1, q)
                  if char[a] == k * (1 if x in squares else -1)]
        assert len(subset) == (q+1)*(q-1)//2
        for (x, a), (y, b) in combinations(subset, 2):
            assert (dist(x, y)-a*b-c) % q
            probed["circle pairs"] += 1
    print(q, dict(probed), flush=True)


if __name__ == "__main__":
    for prime in (5, 7):
        check(prime)
