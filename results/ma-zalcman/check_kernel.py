"""Finite checks for kernel.md. The proof uses no finite cutoff."""

from decimal import Decimal as Real, getcontext

getcontext().prec = 90


def coefficients(q, count):
    """Multiply Laurent polynomials by 2(1-q)+q(z+1/z)."""
    prev = [Real(0)] * (count + 2)
    current = prev.copy()
    current[0] = Real(1)
    for j in range(1, count + 1):
        yield current
        nxt = [Real(0)] * (count + 2)
        for k in range(j + 1):
            nxt[k] = (2 * (1 - q) * current[k] - prev[k]
                      + q * (current[abs(k - 1)] + current[k + 1]))
        prev, current = current, nxt


def derivative(r, y, k, negative):
    """D(r) or D(-r), expressed using the two hyperbolic functions."""
    a, b = (1 - r) / (2 * r.sqrt()), (1 + r) / (2 * r.sqrt())
    if negative:
        a, b = b, a
    c = (a*a + (-1 if negative else 1)*y*y).sqrt()
    rho = (y/(a+c))**2
    sign = (-1)**k if negative else 1
    return sign * b * rho**k / (8*r*a*c) * (1/a + a/(c*c) + 2*k/c)


def run():
    ys = [Real(s) for s in ("0.001", "0.1", "0.25", "0.5", "0.81",
                            "0.975", "0.99999", "0.99999999999", "1")]
    identities = cases = 0
    for y in ys:
        table = list(coefficients(y*y, 160))
        # At r=1/3 the omitted derivative tails are bounded by
        # sum_{j>160} j^2 (1/3)^(j-1) < 1e-70.
        r = Real(1)/3
        for k in range(1, 13):
            for negative in [False, True]:
                v = -r if negative else r
                expected = sum(j * row[k] * v**(j-1)
                               for j, row in enumerate(table, 1))
                assert abs(expected - derivative(r, y, k, negative)) < Real("1e-65")
                identities += 1
        for L in (2, 5, 17, 40, 80):
            r = (-Real(1)/(100*L)).exp()
            a = (1-r)/(2*r.sqrt())
            d = (a*a + 1 - y*y).sqrt()
            for k in range(1, 2*L):
                plus = derivative(r, y, k, False)
                minus = derivative(r, y, k, True)
                assert abs(minus) <= plus*(a/d + Real("1e-57"))
                for N in range(max(k+1, L), 2*L+1):
                    single = table[N-1][k]
                    radial = (plus + (-1)**(N-1)*minus)/(2*L*L)
                    assert -Real("1e-78") <= single <= radial + Real("1e-58")
                    cases += 1
    print(f"{identities} derivative comparisons and {cases} parity samples passed")


if __name__ == "__main__":
    run()
