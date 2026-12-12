"""Interval estimates for 0.85 <= nt <= 5. Python 3.12 and python-flint 0.9.0.
Use with assertions enabled. See BAND.md.
"""

from flint import arb, ctx

ctx.prec = 80
zero = arb(0)
one = arb(1)
pi = arb.pi()


def q(a, b=1):
    return arb(a) / b


def lc(x):
    return -(x / 2).tanh().log()


X0 = q(628, 100)
S0 = q(85, 100)
SPLITS = [
    (85, 200, 550, 850, 1250, 1050),
    (200, 350, 500, 760, 1180, 1000),
    (350, 500, 430, 700, 1130, 960),
]


def core(low_s, s):
    f = (1 - s * s / 60) / (1 + s * s / 60) ** 2
    g = (q(14, 10) * f).sqrt()
    R = (4 - arb(13).sqrt()).min(low_s * low_s / 60)
    h = (R / low_s**2) * (1 - R / 3) / (1 + R) ** 3
    pieces = 400
    step = q(8, pieces)
    total = zero
    assert q(1001, 1000) > 1 + (s / 79) ** 2 / 12
    for i in range(pieces):
        a = i * step
        b = (i + 1) * step
        x = (b / g).min(X0)
        y = x * x / (4 * pi**2 + low_s * low_s)
        assert y < 1
        A = (1 - x * x / (2 * (60 - s * s))) * a * a / 2
        L = (1 + (x / low_s) ** 2).sqrt()
        P = b * b * s * x * h / ((1 - y) * f)
        j = 1 - (x / 79) ** 2 / 8 - P * P / 2 - q(1001, 1000) * x / low_s * P
        if j > 0 and b <= g * X0:
            total += (-b * b / 2 / (1 - y)).exp() * j
        else:
            total += (-A).exp() * j.max(-L).min(zero)
    c = (1 - X0 * X0 / (2 * (60 - s * s))) / 2
    tail = (1 + (X0 / low_s) ** 2).sqrt() * (-64 * c).exp() / (16 * c)
    return (2 / pi).sqrt() * (total * step - tail)


def central():
    assert 4 * 25 / (4 * pi**2 + 25) < q(8, 5)
    # f'' and h'' have the required signs for 0 <= u <= 0.64.
    assert 25 / (4 * pi**2) < q(64, 100)
    s = S0
    while s < 5:
        low_s = s
        s = (s + q(1, 4)).min(arb(5))
        r = core(low_s, s)
        print("inner", low_s, s, r, flush=True)
        assert r > q(60, 100)


def totals():
    n = 79
    X = q(36, 10)
    for a, _, d, e, f, g in SPLITS:
        s = q(a, 100)
        c = [
            10 - X0 + (100 - X0 * X0) / (2 * s),
            X * arb(n).sqrt() + X * X * n / (2 * s),
            pi * n + 4 * n * n / s,
            (pi - q(294, 100)) * n * (1 + 2 * n / s),
        ]
        r = (
            q(8, 10)
            * q(n, 36).sqrt()
            * sum(x * q(-k, 100).exp() for x, k in zip(c, [d, e, f, g]))
        )
        print("total", a, r)
        assert r < q(58, 100)


def long_line():
    m = 27
    n = 5 * m
    assert q((m + 1) * (2 * m + 1), 6 * m * m) < q(353, 1000)
    # m*theta <= 4. Each of the two ranges uses a lower bound J
    # at x0 and the additional 0.6 log(x/x0).
    assert 1 / (1 + (5 / X0) ** 2) > q(6, 10)
    # m*theta >= 4, s >= 2. The exponential majorant has an
    # additional 0.3 log(0.2/q) in each of three ranges.
    assert q(1, 1).sinh() < q(118, 100)
    worst = zero
    for i in range(85, 500, 5):
        low_s = q(i, 100)
        s = q(i + 5, 100)
        cost = lc(4 * low_s / 5) + q(1, 3 * m)
        low = zero
        for x, Y in [(X0, 3), (arb(15), 4)]:
            loss = q(353, 1000) * ((q(Y, 2) / q(Y, 2).sin()).log() + (s / 5) ** 2 / 24)
            J = (1 + (x / s) ** 2).log() / 2 - loss - cost
            assert m * J > 3
            low += (-m * J).exp() * (
                x / (q(6, 10) * m - 1) + x * x / low_s / (q(6, 10) * m - 2)
            )
        if i < 200:
            high = (pi * n + 4 * n * n / low_s) * (q(1, 3) - m * q(495, 1000)).exp()
        else:
            high = zero
            for Y, Z in [(4, 7), (7, 12), (12, None)]:
                r = q(1, 2 * m) + 1 / (2 * m * q(Y, 2 * m).sin())
                d = (s / 5) / (s / 5).sinh()
                assert (1 - r) * d / 2 > q(3, 10)
                J = ((1 - r) * lc(s / 5) + (1 - r + r * r.log()) * d) / 2 - cost
                assert J * m > 3
                if Z is None:
                    w = pi * n + 4 * n * n / low_s
                else:
                    w = 5 * (Z - Y) + q(25 * (Z * Z - Y * Y), 2) / low_s
                high += w * (-m * J).exp()
        T = q(8, 10) * q(m, 12).sqrt() * (low + high)
        assert T < q(58, 100), (i, low, high, T)
        worst = worst.max(T)
    print("long", worst)
    # Cauchy bound at radius 2/n, Y>=4.
    assert 2 * q(1).cosh() / (4 * (1 - q(2, 27) ** 2 / 6)) < q(774, 1000)
    assert q(2).sinh() / 2 < q(1814, 1000)
    # 2 gamma q C + gamma^2 q^2 E <= exp(1.78q)-1.
    # Divide by q and compare a quadratic at sqrt(q/0.2).
    A = q(178, 100) ** 2 / 10
    B = 4 * q(774, 1000) / 5
    C = q(178, 100) - q(4, 5) * q(1814, 1000)
    assert A > 0 and 4 * A * C > B**2
    j = -4 * q(4, 5).log() + q(2).log() - q(89, 100)
    j -= ((2 * pi * m).log() / 2 + q(12, 100) / m) / m
    j -= (q(4, 5).cosh() / q(4, 5)).log() / arb(m).sqrt()
    j -= q(4, 25 * 72)
    print("cauchy", j)
    assert j > q(495, 1000)


def target(n, goal, d):
    return (q(goal, 100) + q(d, 2) * (arb(n) / 79).log()) / n


def exchange(p, n, s):
    u = 1 - p
    r = (u / n).sqrt()
    h = p - r
    if not h > 0:
        return None
    M = lc(s * h)
    a = r * M
    b = u / (h * n) * ((1 + 2 * n / s).log() - M).max(one)
    return a if a >= 2 * b else b + a * a / (4 * b)


# High angles, scaled by sqrt(n) from X on.
# H2 uses H1 at a packed cap. G uses the Gaussian binomial.
def high_box(N, X, P, rows, low_s, s, goals, K=40, G=None, level=0):
    if G is not None:
        K = 16
        P0 = P.min(1 - G)
        cost = exchange(P, N, low_s)
        tail = 2 * ((-low_s * K * P0).exp() + (-low_s * K * (1 - P0)).exp()) / K
    else:
        assert (rows + 1) * (N * P - 1) - N >= rows
        cost = zero
    terms = []
    for j in range(1, K + 1):
        u = j * s
        y = u / N
        a = (y / 2).sinh() ** 2
        if G is None:
            A = y / y.expm1()
            B = A + y / 2
            C = (-low_s * j * P).exp()
            D = (-low_s * j * (1 - rows * P)).exp()
            E = (-y).exp()
            H = A * ((1 - C) * (-rows * y).expm1() / (-y).expm1() + E**rows * (1 - D))
            terms.append((j, u, a, H, B, A * (-u).exp()))
        else:
            d = (-low_s * j * P0).exp()
            c = (-low_s * j * (1 - P0)).exp()
            terms.append((j, u, a, (1 - c) * (1 - d), c + d + c * d, None))

    def lower(x, y):
        theta = x.union(y)
        vals = []
        for j, u, a, H, B, D in terms:
            b = (theta * (q(j, 2))).sin().abs_lower()
            W = None
            if b > 0:
                W = 1 / (N * b * b)
            if j * y <= 5:
                tmp = (y / (X * (j * y / 2).sin())) ** 2
                W = tmp if W is None else tmp.min(W)
            if W is None:
                z = -one if G is None else H - 1 - B
            else:
                V = W * a * N
                v0 = 1 / (1 + V)
                eta = (V * v0).sqrt()
                if G is None:
                    loss = u * W
                    if b > 0:
                        loss = loss.min(1 / b)
                    Z = (H - loss * (1 + a) / 4).max(zero) - B
                    z = (Z.min(v0 * Z) + D * (1 - eta)).max(-one)
                else:
                    z = H - V * v0 - eta * B
            vals.append((z / (j * j)).lower())
        ans = sum(vals)
        score = ans - (q(1, K) if G is None else tail)
        for d in range(2, 10):
            deduction = (q(1, K) - q(1, d * (K + d))) if G is None else tail
            score = score.max(ans - sum(vals[d - 1 :: d]) - deduction)
        return score

    def cover(x, y, goal, depth=0):
        r = lower(x, y)
        if r > s * (goal + cost):
            return 1
        if depth >= 9 + level:
            if level >= 8:
                raise ArithmeticError(
                    (N, X, P, G, low_s, s, x, y, r * N / s - N * cost, goal * N)
                )
            return 0
        h = (x + y) / 2
        a = cover(x, h, goal, depth + 1)
        if not a:
            return 0
        b = cover(h, y, goal, depth + 1)
        return a + b if b else 0

    end = q(294, 100)
    k = cover(end, pi, target(N, goals[1], 5))
    h = cover(zero, end, target(N, goals[0], 5)) if k else 0
    if h:
        return h + k
    mid = (low_s + s) / 2
    return high_box(N, X, P, rows, low_s, mid, goals, K, G, level + 1) + high_box(
        N, X, P, rows, mid, s, goals, K, G, level + 1
    )


def high_angles():
    for N, X, P, r in [(2500, 125, 10, 10), (79, 225, 30, 3), (79, 360, 46, 2)]:
        assert r * P <= 100
        for low_s, s, _, _, a, b in SPLITS[::-1]:
            n = high_box(N, q(X, 100), q(P, 100), r, q(low_s, 100), q(s, 100), (a, b))
            print("high H", N, X, low_s, n, flush=True)
    for a, b in [
        (46, 53),
        (53, 60),
        (60, 64),
        (64, 67),
        (67, 70),
        (70, 74),
        (74, 78),
        (78, 80),
    ]:
        N = max(79, 2700 // (100 - a))
        for low_s, s, _, _, c, d in SPLITS[::-1]:
            n = high_box(
                N,
                q(36, 10),
                q(a, 100),
                None,
                q(low_s, 100),
                q(s, 100),
                (c, d),
                G=q(b, 100),
            )
            print("high G", a, b, low_s, n, flush=True)


QUADRATIC = [
    [125, 325],
    [150, 359],
    [175, 386],
    [200, 408],
    [225, 427],
    [250, 442],
    [275, 456],
    [300, 467],
    [350, 486],
    [400, 501],
    [450, 513],
    [500, 522],
    [550, 531],
    [600, 538],
    [700, 549],
    [800, 558],
    [900, 565],
    [1000, 571],
    [1200, 580],
    [1500, 589],
    [2000, 598],
    [2500, 604],
    [3000, 608],
    [4000, 613],
    [5000, 616],
    [7000, 619],
    [10000, 622],
]


def check_table():
    for z0, c0 in QUADRATIC:
        r = q(z0, 100)
        u = q(c0, 200)
        assert u < pi
        assert (u / u.sin()).log() + (u / r) ** 2 / 6 < (1 + 1 / r**2) * (
            1 + r**2
        ).log() / 2


def quad(a, b, x, y, n, low_s, s, theta):
    if y is None:
        return -one
    ratio = x / s
    for z, c in reversed(QUADRATIC):
        if ratio >= q(z, 100):
            break
    assert ratio > q(125, 100)
    F = (1 + ratio**2).log() / 2
    h = b * b / 3 + (q(4, 3) - 5 * a / 6) / n + 1 / (3 * n * n)
    H = F * (1 - (y / q(c, 100)) ** 2 * h)
    T = pi * pi / 6
    for j in [1, 2]:
        u = j * s
        w = u / (2 * n)
        v = theta * j / 2
        r = s / x * (w.sinh() / w) * (v / v.sin())
        A = (2 * w) / (2 * w).expm1()
        T -= (-u).exp() * A * (1 - r / (1 + r * r).sqrt()) / (j * j)
    top = (pi * pi / 6) * y * y / (low_s * low_s + y * y)
    return H - T.min(top) / low_s


def gbound(a, b, x, y, n, low_s, s, theta):
    cost = exchange(a, n, low_s)
    K = 12
    P = a.min(1 - b)
    if y is not None:
        t = ((1 - a) / n).sqrt() * (1 + (y / low_s) ** 2).log() / 2
        cost = t if cost is None else cost.min(t)
    if cost is None or not cost < 1:
        return -one
    while K < 96 and K * low_s * P < 5 and 2 * K * theta < 5:
        K *= 2
    assert K * theta < 5
    total = zero
    for j in range(1, K + 1):
        c = (-j * low_s * P).exp()
        d = (-j * low_s * (1 - P)).exp()
        w = s * j / (2 * n)
        v = theta * j / 2
        r = s / x * (w.sinh() / w) * (v / v.sin())
        z = r / (1 + r * r).sqrt()
        H = (1 - c) * (1 - d)
        Y = H - z * z - z * (c + d + c * d)
        if j <= 3 and y is not None and c + d < 1:
            W = x.union(y) * j
            t = a.union(b)
            U = (-j * low_s * a).exp().union((-j * s * b).exp())
            V = (-j * low_s * (1 - b)).exp().union((-j * s * (1 - a)).exp())
            J = (
                U * (W * t).sin()
                + V * (W * (1 - t)).sin()
                - (-j * low_s).exp().union((-j * s).exp()) * W.sin()
            )
            B = (1 + w * w / 3) * z * z * (1 + c) * (1 + d) + s / x * J.upper().max(
                zero
            )
            Y = Y.max(H - B)
        total += Y / (j * j)
    tail = 2 * ((-K * low_s * P).exp() + (-K * low_s * (1 - P)).exp()) / K
    return (total - tail) / s - cost if total > tail else -one


def moderate_case(p1, p2, X, l0, s0, c, d):
    def solve(a, b, f, g, low_s, s, goal, power, depth=0):
        x = 1 / g
        y = 1 / f if f > 0 else None
        n = arb(79).max(27 / (1 - a)).max((x / X) ** 2)
        bound = target(n, goal, power)
        theta = X / n.sqrt()
        if y is not None:
            theta = theta.min(y / n)
        r = quad(a, b, x, y, n, low_s, s, theta)
        if r > bound:
            return 1
        h = gbound(a, b, x, y, n, low_s, s, theta)
        if h > bound:
            return 1
        r = r.max(h)
        if s < 2:
            for e in [q(18, 10), q(15, 10), arb(2)]:
                if e >= s:
                    h = (
                        gbound(a, b, x, y, n, e, e, theta)
                        - (e * e - low_s * low_s) / 72
                    )
                    if h > bound:
                        return 1
                    r = r.max(h)
        if depth >= 36:
            raise ArithmeticError((a, b, x, y, low_s, s, n, r * n, bound * n))

        def sub(p, q, u, v, y, z):
            return solve(p, q, u, v, y, z, goal, power, depth + 1)

        dp = (b - a) / (a.min(1 - b))
        dt = 2 * (s - low_s) / s
        dx = (g - f) / g
        if dt >= dp and dt >= dx:
            w = (low_s + s) / 2
            return sub(a, b, f, g, low_s, w) + sub(a, b, f, g, w, s)
        if dp >= dx:
            w = (a + b) / 2
            return sub(a, w, f, g, low_s, s) + sub(w, b, f, g, low_s, s)
        w = (f + g) / 2
        return sub(a, b, f, w, low_s, s) + sub(a, b, w, g, low_s, s)

    for f, g, goal, power in [(q(1, 10), 1 / X0, c, 1), (zero, q(1, 10), d, 3)]:
        n = solve(q(p1, 100), q(p2, 100), f, g, q(l0, 100), q(s0, 100), goal, power)
        print("moderate", p1, l0, goal, n, flush=True)


def moderate_angles():
    check_table()
    for p1, p2, X in [(30, 80, 360), (2, 30, 225)]:
        for low_s, s, c, d, _, _ in SPLITS[::-1]:
            moderate_case(p1, p2, q(X, 100), low_s, s, c, d)


def short_lines():
    X = q(125, 100)
    P = q(2, 100)
    N = 2500
    U = q(625, 100)
    assert target(N, 850, 3) < q(6, 1000)
    # Quadratic cases, both before and after deletions.
    worst = arb(10)
    for x, y in [(X0, 25), (arb(25), 100), (arb(100), None), (U / P, None)]:
        for i in range(85, 500):
            a = q(i, 100)
            b = q(i + 1, 100)
            r = x / b
            for z, c in reversed(QUADRATIC):
                if r >= q(z, 100):
                    break
            H = U**2 / 3 + X**2 * (q(4, 3) + q(1, 3 * N))
            if y is not None:
                H = arb(y * y) * (P**2 / 3 + q(4, 3 * N) + q(1, 3 * N * N))
            lhs = (1 - H / q(c, 100) ** 2) * (1 + r * r).log() / 2
            if y is None and x > 200:
                lhs *= q(9, 10)
            val = lhs - pi * pi / (6 * a)
            if y is not None:
                val = lhs - pi * pi / (6 * a) * (y * y / (a * a + y * y))
            worst = worst.min(val)
            assert val > q(1, 100), (x, y, a, b, c, val)
    print("short", worst)
    # Lower bound for the gain per deleted cell.
    v = P / q(9, 10)
    assert 1 - (X / 250 / 2) ** 2 / 6 > q(999, 1000)
    for low, hi, k in [(S0, q(5, 2), q(1, 2)), (q(5, 2), arb(5), q(1, 4))]:
        C = 2 * (hi / 2).cosh() / (q(999, 1000) * U)
        J = (
            q(9, 10).log() / 2
            + 1
            - v
            + k.log()
            - k * C * v.sqrt()
            - k * k * hi.sinh() / (2 * hi)
        )
        J -= ((2 * pi * 1250).log() / 2 + q(12, 125000)) / 1250
        M = (q(5, 2) / low * (1 + (2 * hi * P / 5) ** 2 / 3)).log()
        J -= q(3, 10) * P.log() + M / 5 + arb(2).log() / 20
        print("deletion", J)
        assert J > q(1, 10)
        assert P**3 * hi**3 + 50 * hi**2 * P < 2 * q(5, 2) ** 3
        assert 50 / (hi * P) > q(25, 10) / low * 3


if __name__ == "__main__":
    central()
    totals()
    long_line()
    moderate_angles()
    high_angles()
    short_lines()
    print("PASS")
