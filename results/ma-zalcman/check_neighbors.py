"""Check the common Milin integral for a chain with one change of direction.

Put x = exp(-u), a = exp(-T). Through time T drive at -1, then at +1.
The normalized map is K/(1+4(a/x)K) on the first interval and -K(-z)
afterwards. Its logarithmic coefficients are Chebyshev polynomials in a/x.
All integrated products below are exact Laurent polynomials.
"""

from fractions import Fraction


def add(*terms):
    result = {}
    for weight, p in terms:
        for k, value in p.items():
            result[k] = result.get(k, 0) + weight * value
    return {k: v for k, v in result.items() if v}


def mul(p, q):
    result = {}
    for i, a in p.items():
        for j, b in q.items():
            result[i+j] = result.get(i+j, 0) + a*b
    return {k: v for k, v in result.items() if v}


def run(N=18):
    one, x = {0: 1}, {1: 1}
    angle = {0: 1, 1: -2}
    t = [one, angle]
    for k in range(2, N):
        t.append(add((2, mul(angle, t[-1])), (-1, t[-2])))

    # t and R are polynomials in y = a/x. Differentiating with respect
    # to u acts as y*d/dy. R is formed from the prefix independently.
    r2 = [{}]
    pref = one
    for k in range(1, N):
        sign = (-1)**k
        r = add((1, pref), (sign, t[k]))
        assert {i: i*c for i, c in t[k].items() if i} == add((k*sign, r))
        r2.append(mul(r, r))
        pref = add((1, pref), (2*sign, t[k]))

    # Build the Fourier polynomials in x, starting with U_0.
    prev = [{} for _ in range(N+1)]
    row = [one] + [{} for _ in range(N)]
    count = 0
    for j in range(2, N+1):
        nxt = []
        for k in range(N):
            delta = add((1, row[abs(k-1)]), (1, row[k+1]), (-2, row[k]))
            nxt.append(add((2, row[k]), (-1, prev[k]), (1, mul(x, delta))))
        prev, row = row, nxt + [{}]
        # Compare coefficients as polynomials in a. Integrating
        # x^l (a/x)^b dx/x from a to 1 gives (a^b-a^l)/(l-b)
        # or a^b log(1/a) when l=b. The log terms must cancel.
        exact, logs, target = {}, {}, {}
        for k in range(1, j):
            target = add((1, target), (Fraction(j-k, k), one),
                         (-Fraction(j-k, k), mul(t[k], t[k])))
            for l, u in row[k].items():
                for b, v in r2[k].items():
                    if l == b:
                        logs[b] = logs.get(b, 0) + u*v
                    else:
                        w = Fraction(u*v, l-b)
                        exact[b] = exact.get(b, 0) + w
                        exact[l] = exact.get(l, 0) - w
        assert not any(logs.values())
        assert {k: c for k, c in exact.items() if c} == target
        count += 1
    print(f"{N-1} chain equations and {count} exact Milin integral identities passed")


if __name__ == "__main__":
    run()
