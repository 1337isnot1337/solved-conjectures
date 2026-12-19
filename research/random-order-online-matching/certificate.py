"""Integer certificate for the nested-pool bound, used with the written proof."""

from fractions import Fraction as Q

F = {2: 452771, 3: 123818, 4: 145213, 8: 57887, 9: 57057}
G = {20: 5670, 21: 79815, 22: 25138}
W = 10**6
H = W - sum(F.values()) - sum(G.values())
A, B, C = 90, 6, 4  # percentages
L = A + B
R = 10**14


def ceildiv(x, y):
    return -(-x // y)


def require(test):
    if not test:
        raise ArithmeticError("certificate failed")


def log_upper(x):
    """Upper bound on the natural logarithm, for a rational x >= 1."""
    def small(v):
        u = (v - 1) / (v + 1)
        return 2 * (sum(u**i / i for i in range(1, 24, 2))
                    + u**25 / (25 * (1 - u*u)))

    k = 0
    while x >= 2:
        k += 1
        x /= 2
    return k * small(Q(2)) + small(x)


def offline(N=160):
    D = N*N
    grid = [D - i*i for i in range(N+1)]
    psi = {}
    for x in grid:
        num = Q(x) if x == D else x - (D-x) * log_upper(Q(D, D-x))
        psi[x] = R * num // D
    # Round each positive monomial up in units of 1/R.
    def upper(poly, x, d):
        return sum(ceildiv(R * w * x**i, W * d**i) for i, w in poly.items())

    worst = 0
    for x in grid:
        p = 100 * upper(F, x, D) - A * psi[x]
        for y in grid:
            v = p + 100 * upper(G, A*x + B*y, L*D) - B * psi[y]
            worst = max(worst, v)
    err = Q(worst, 100*R) + Q(9*L, 800*D)
    print("offline grid", N, "deficit at most", err)
    require(err < Q(6, 100000))
    return 1 - err


def online(N=12000, F=F):
    # y and w are fractions within the middle and outer strata, z is total.
    # All use the same fixed-point scale R. Exponentials are lower bounds.
    d = Q(100 * sum(i*v for i, v in F.items()), W*A)
    e = Q(100 * sum(i*v for i, v in G.items()), W*L)
    require(d+e < N and H > 0)

    def step(r):
        return (1-r/N) * R // 1

    def poly_lower(poly, x, den):
        return sum(R*v*min(den, max(0, x))**i // (W*den**i) for i, v in poly.items())

    sd, se = step(d), step(e)
    ed = ee = R
    y = w = z = 0
    pos = R
    upstep = (1+e/N) * R // 1
    for _ in range(N):
        # pos/R bounds exp(et) from below at the left endpoint.
        ed = ed * sd // R
        ee = ee * se // R
        M = B*R + A*ed
        U = C*R + M*ee//R
        dy0 = ceildiv(100*H*R**2, W*(M + C*pos))
        missing = poly_lower(G, L*R**2 - M*(R-y), L*R**2)
        dy1 = ceildiv(100*R*(sum(G.values())*(R//W) - missing), M)
        y += ceildiv(dy0 + dy1, N)
        w += ceildiv(100*H*R**2, W*U*N)
        pos = pos * upstep // R
        pf = poly_lower(F, 100*z-B*y-C*w, A*R)
        pg = poly_lower(G, 100*z-C*w, L*R)
        require(0 <= pf+pg <= R)
        z += ceildiv(R-pf-pg, N)
        require(0 <= y < R and 0 <= w < R and 0 <= z < R)
    print("online steps", N, "scaled endpoint bounds", y, w, z)
    return Q(z, R)


if __name__ == "__main__":
    require(R % W == 0 and A+B+C == 100)
    lower, upper = offline(), online()
    print("ratio at most", upper/lower)
    require(upper/lower < Q(8169, 10000))
