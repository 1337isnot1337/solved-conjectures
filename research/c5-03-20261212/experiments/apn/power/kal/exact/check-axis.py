"""Exact checks of the vertical counts, root pairing and cubic correlation."""

from array import array


def tables(m):
    q = 1 << m
    modulus = q + {2: 3, 4: 3, 6: 3, 10: 9, 20: 9}[m]
    power = array("I", [0]) * (q - 1)
    log = array("i", [-1]) * q
    x = 1
    for i in range(q - 1):
        assert x and log[x] == -1
        log[x] = i
        power[i] = x
        x <<= 1
        if x >= q:
            x ^= modulus
    assert x == 1
    return power, log


def direct(n):
    """Run on the original input field, without a Walsh formula."""
    Q, q = 1 << n, 1 << (n // 5)
    power, log = tables(n)
    d = (Q - 1) // (q - 1) - 2
    f = array("I", [0]) * Q
    for i, x in enumerate(power):
        f[x] = power[i * d % (Q - 1)]
    counts = [0, 0, 0]
    for x in range(2, Q, 2):
        y = 1 ^ f[x] ^ f[x ^ 1]
        assert y
        counts[log[y] % 3] += 1
    G = -((-2) ** (n // 2))
    assert [6*z for z in counts] == [Q-2+2*G, Q-2-G, Q-2-G]
    print("dimension", n, "vertical counts", *counts)


def coefficients(histogram):
    """A + B omega in the basis 1, omega with 1 + omega + omega^2 = 0."""
    a, b, c = histogram
    return a - c, b - c


def check(m):
    q, g = 1 << m, -((-2) ** (m // 2))
    K, U = range(q), range(2, q)
    power, log = tables(m)
    mul = [[power[(log[x] + log[y]) % (q - 1)] if x and y else 0
            for y in K] for x in K]
    inv = [0] + [power[-log[x]] for x in range(1, q)]
    psi = []
    for x in K:
        z = 0
        for _ in range(m):
            z = mul[z][z] ^ x
        assert z in (0, 1)
        psi.append(1 - 2*z)

    T = []
    for x in K:
        a = [0, 0, 0]
        for y in U:
            if x != y:
                a[(log[y] + log[1 ^ y] - log[x ^ y]) % 3] += 1
        v, b = coefficients(a)
        assert b == 0
        T.append(v)

    # R(z) and V grouped by the multiplicative ratio of the two parameters.
    R = [mul[z][power[2*(log[z] - log[z ^ 1]) % (q - 1)]] for z in K]
    V = [[0, 0, 0] for _ in K]
    for t in U:
        for b in U:
            c = power[(log[t] + log[b ^ 1] - log[b] - log[t ^ 1]) % (q-1)]
            for z in U:
                V[c][(log[t] - log[z]) % 3] += psi[mul[t][z] ^ mul[b][R[z]]]
    V = list(map(coefficients, V))
    assert V[1] == (1 - g, 0)

    # Enumerate irreducible cubics and cubes of linear polynomials directly.
    # For the quadratic, count how many elements of the base are roots.
    N = [0] * q
    L = [[0, 0, 0] for _ in K]
    if q <= 16:
        for p in K:
            for v in K:
                values = {mul[x][mul[x][x ^ p] ^ v] for x in K}
                for w in power:
                    n3 = 3 if w not in values else int(v == mul[p][p] and w == mul[p][v])
                    if not n3:
                        continue
                    if p == 1:
                        N[mul[v][inv[w]]] += n3
                    for c in power:
                        b = mul[c][w]
                        H = v ^ 1 ^ p ^ b
                        if H:
                            n2 = 2 - sum(mul[x][x ^ 1 ^ p] == b for x in K)
                            L[c][log[H] % 3] += n3*n2
        assert N[0] == q-1 and N[1] == 1
        for c in power:
            a, b = V[c]
            i, j = 0, 0
            if c != 1:
                x = mul[c][inv[c ^ 1]]
                assert N[c] == q + 1 + T[x]
                hist = [0, 0, 0]
                hist[-log[x] % 3] = T[inv[x]]
                i, j = coefficients(hist)
            assert coefficients(L[c]) == (g*(1-a) + 2*q*i, -g*b + 2*q*j)
        assert coefficients([sum(N[c]*L[c][j] for c in power)
                             for j in range(3)]) == (-g*q*q, 0)

    # Check both correlations, including the repeated-root correction.
    for j in (0, 1):
        dot = sum((q+1+T[mul[c][inv[c ^ 1]]])*V[c][j] for c in U)
        assert dot + V[1][j] == (q+1 if j == 0 else 0)
    B = [0, 0, 0]
    for p in power:
        for w in U:
            B[(log[w] - log[p]) % 3] += psi[mul[p][R[w]]]*T[inv[p]]
    assert coefficients(B) == (q*(g-1)+g-q, 0)
    print("base", q, "weighted V", q+1, "Mellin sum", coefficients(B)[0])


if __name__ == "__main__":
    for m in (2, 4, 6):
        check(m)
    for n in (10, 20):
        direct(n)
