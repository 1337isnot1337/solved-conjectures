"""Outward-rounded enclosures for W <= 4 in BKS 8.3(1).

See SHORT-ROWS.md. python-flint 0.9.0, Python 3.12.
"""

from flint import arb, ctx

ctx.prec = 80


def q(a, b=1):
    return arb(a) / b


def sh(x):
    if x == 0:
        return q(1)
    y = x / 2
    return y.sinh() / y


def sinc_cap(x):
    if x > 2 * arb.pi():
        return q(1, 4)
    if x == 0:
        return q(1)
    return max(q(1, 4), (x / 2).sin() / (x / 2))


def compact_scalar():
    """Step through U = t(L+d), using monotone endpoint bounds."""
    for i in range(800):
        lo = q(i, 100)
        u = q(i + 1, 100)
        p = max(q(516, 100), 8 - u, 31 * (q(63, 64) * lo - 4))
        z = q(63, 64) * lo
        # Numerator bounds per uncanceled factor, using t <= U/64.
        A = (2 + q(468, 1000) * (-2 * z).exp()) * (-z).exp() / p
        J = q(329, 100)
        if i > 0:
            J = min(J, (z * z + 2 * z + 2) * (-z).exp() / (1 - (-z).exp()) ** 2)
        J /= p
        E = 1 / sh(u / q(3).sqrt()) ** 2 - J
        assert E > q(21, 100), (i, E)
        if i < 500:
            assert E > q(45, 100), (i, E)
        if lo < 2 * arb.pi():
            R = (
                -q(92, 1000) * min(u * u, arb.pi() ** 2) / 3 - q(28, 1000) * u * u
            ).exp()
            for x in (q(1, 2), q(1)):
                loss = ((1 + x * x * R).log() - x * x * J) / 2
                assert loss > q(15, 1000), (i, x, loss)
        if lo < arb.pi():
            R = (-(q(92, 1000) + q(84, 1000)) * u * u / 3).exp()
            assert (1 + R).log() / 2 - A > q(31, 1000), (i, (1 + R).log() / 2 - A)
    print("scalar passed", flush=True)


def compact_grid(N):
    """Cover 0 <= Z <= W <= 4 and U = W+Z >= 1 by squares."""
    count = 0
    for j in range(N // 2, 4 * N):
        W0 = q(j, N)
        W = q(j + 1, N)
        for i in range(j + 1):
            if i + j + 2 < N:
                continue
            Z0 = q(i, N)
            Z = q(i + 1, N)
            u0 = W0 + Z0
            u = W + Z
            t = u / 64
            p = max(q(516, 100), 8 - u, 32 * (W0 * Z0).sqrt() - u)
            f = min(q(1, 3), W / 8)
            if i > 0:
                f = min(f, (W / Z0).sqrt() / 32)
            m = (1 - f) * q(31, 32)
            # m is a lower bound for (d-1)(L-1)/n.
            v = q(63, 64) * u0
            # a bounds the numerator loss above, b bounds the sum
            # of exponential weights below, both per remaining factor.
            a = (2 + q(468, 1000) * (-2 * v).exp()) * (-v).exp() / p
            b = (-u / 2).exp() * sh(W0 - t) * sh(max(q(0), Z0 - t)) / sh(t) ** 2
            assert m * (q(67, 100) * b - a) > q(20, 1024), (i, j, m, b, a)

            def factor(y, x, t=t):
                """Upper bound for one normalized geometric sum."""
                y = max(q(0), y - t)
                num = sinc_cap(x * y) / sh(y)
                return min(
                    q(1), ((1 + x * x * num * num) / (1 + q(98, 100) * x * x)).sqrt()
                )

            for x0, target in ((q(1, 2), 7), (q(1), 20)):
                x = max(x0, arb.pi() / u)
                r = factor(W0, x) * factor(Z0, x)
                loss = m * (b * (1 - r) - a)
                assert loss > q(target, 1024), (i, j, x, r, m, b, a, loss)
            count += 1
    print(count, "boxes passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    compact_scalar()
    compact_grid(32)
