#!/usr/bin/env python3
"""Exact finite checks for trace.md. No optimization or floating point arithmetic."""
from fractions import Fraction as Q
from itertools import combinations, product


def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def scale(a, z):
    return a * z[0], a * z[1]


def sub(z, w):
    return add(z, scale(-1, w))


def conj(z):
    return z[0], -z[1]


def mul(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def norm(z):
    return z[0] ** 2 + z[1] ** 2


def tree(word):
    # Two moving endpoints. Rotate the unit chord at alternating or repeated pivots.
    points = [(Q(1), Q(0)), (Q(0), Q(0))]
    parent = [None, 0]
    a, b = 0, 1
    for j, side in enumerate(word, 1):
        t = Q(j, 2 * len(word) + 1)
        chord = ((1 - t**2) / (1 + t**2), 2 * t / (1 + t**2))
        if side == 1:
            a = len(points)
            parent.append(b)
            points.append(add(points[b], chord))
        else:
            b = len(points)
            parent.append(a)
            points.append(sub(points[a], chord))
    return points, parent


def circuit(points, pairs):
    # Sum rank-one stresses from affine dependences on four points.
    b = dict.fromkeys(pairs, Q(0))
    for k in range(3, len(points)):
        ids = (0, 1, 2, k)
        alpha = dict.fromkeys(range(len(points)), Q(0))
        for r, i in enumerate(ids):
            x, y, z = (points[j] for j in ids if j != i)
            alpha[i] = (-1)**r * mul(conj(sub(y, x)), sub(z, x))[1]
        assert sum(alpha.values()) == 0
        assert all(sum(alpha[i] * z[h] for i, z in enumerate(points)) == 0 for h in (0, 1))
        for i, j in combinations(ids, 2):
            b[i, j] -= alpha[i] * alpha[j] * norm(sub(points[i], points[j]))
    return b


def check(points, parent, center, equilibrium):
    n = len(points)
    z = [sub(p, center) for p in points]
    pairs = list(combinations(range(n), 2))
    lam = {(i, j): Q(n, 2) if parent[j] == i else Q(0) for i, j in pairs}
    assert sum(lam.values()) == len(pairs)
    if equilibrium:
        b = circuit(z, pairs)
    else:
        b = {e: 1 - lam[e] for e in pairs}
    # The signed pair weights w = b + lambda need not be positive in the
    # circuit test. Only equalities are tested on those data.
    w = {e: b[e] + lam[e] for e in pairs}
    y = list(map(norm, z))
    mean = sum(y) / n
    u = [t - mean for t in y]
    zero = (Q(0), Q(0))
    velocities = [[zero] for _ in range(2)]
    for j in range(1, n):
        i = parent[j]
        d = sub(z[j], z[i])
        for h in (0, 1):
            velocities[h].append(add(velocities[h][i], scale(add(z[i], z[j])[h], (-d[1], d[0]))))
    G = [add((y[0], Q(0)), sub((v[1], -v[0]), a)) for v, a in zip(*velocities)]
    assert [g[0] for g in G] == y
    grad = [zero] * n
    omega = [Q(0)] * n
    signed_degree = [Q(0)] * n
    hess = energy = weighted_var = radial = quartic = Q(0)
    for e in pairs:
        i, j = e
        d = sub(z[i], z[j])
        q = norm(d)
        assert 0 < q <= 1 and (q == 1) == (parent[j] == i)
        inv = scale(1 / q, conj(d))
        for v in velocities:
            ratio = mul(sub(v[i], v[j]), inv)
            hess -= b[e] * mul(ratio, ratio)[0]
        delta, total = y[i] - y[j], y[i] + y[j]
        for k, sign in ((i, 1), (j, -1)):
            grad[k] = add(grad[k], scale(sign * b[e], inv))
            omega[k] += sign * b[e] * delta / q
            signed_degree[k] += b[e]
        energy += w[e] * delta**2 / q
        radial += w[e] * (1 - total) * delta**2 / q
        weighted_var += w[e] * (u[i]**2 + u[j]**2)
        quartic += lam[e] * ((u[i] + u[j])**2 + (2 * total - 1) * delta**2)
    if equilibrium:
        assert grad == [zero] * n
    residual = [mul(p, g)[0] for p, g in zip(z, grad)]
    assert omega == [2 * a - c for a, c in zip(residual, signed_degree)]
    trace = -sum(c * a for c, a in zip(signed_degree, y))
    assert hess == trace + 2 * sum(mul(mul(p, a), g)[0] for p, a, g in zip(z, G, grad))
    tau = sum(t * a for t, a in zip(omega, y))
    assert (2 - 4 * mean) * tau == (
        2 * (radial - weighted_var) + quartic
        + 4 * sum(a**2 * r for a, r in zip(u, residual))
    )
    if equilibrium:
        assert tau == trace == hess and tau >= 0
        return tau > 0
    return mean <= Q(1, 4) or (
        mean <= Q(1, 2) and radial + energy**2 / (2 * len(pairs)) >= weighted_var
    )


def main():
    count = excluded = positive = 0
    for length in range(2, 7):
        for word in product((-1, 1), repeat=length):
            points, parent = tree(word)
            center = tuple(sum(c) / len(points) for c in zip(*points))
            for origin in (center, (Q(3, 7), Q(-1, 9))):
                count += 1
                excluded += check(points, parent, origin, False)
                positive += check(points, parent, origin, True)
    assert (count, excluded, positive) == (248, 173, 248)
    print(f"{count} point/origin tests, {excluded} exclusions, {positive} positive circuit traces")


if __name__ == "__main__":
    main()
