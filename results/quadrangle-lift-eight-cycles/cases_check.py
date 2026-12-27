"""Compare the formulas in cases.md with the original quadratic moments.

Usage: python3 cases_check.py (needs numpy and leading_pairs_check.py beside it).
Every comparison is in the prime field and is an exact equality.
"""
import itertools

import numpy as np

from leading_pairs_check import I_closed, binom_table


def binom(n, k, p):
    r = 1
    while n or k:
        a, b, c = n % p, k % p, 1
        if b > a:
            return 0
        for i in range(b):
            c = c*(a - i)*pow(i + 1, -1, p) % p
        r, n, k = r*c % p, n//p, k//p
    return r


def moment(N, D, K, H, p, q, B, I):
    """First path family at totals K,H, divided by the leading coefficients and C^(H/2)."""
    L, h = (q - 1)//2, H//2
    r, j = np.arange(1, H), np.arange(1, K)
    g, w = B[D, r]*B[D, H-r] % p, B[N, j]*B[N, K-j] % p
    r, g, j, w = r[g != 0], g[g != 0], j[w != 0], w[w != 0]
    G, W, A = int(g.sum()), int(w.sum()), I[:, L+r-h] @ g % p
    even = r % 2 == 0
    a, b = r[even]//2, (H - r[even])//2
    Z = lambda x: (I[0, L-x] + I[:, L+x] - I[:, L-x]) % p
    t = int(I[0, L-h] + I[K, L+h] + I[K, L-h])*W*G + 2*int(w @ A[j])
    t -= 2*G*int(w @ I[j, L-h]) + 2*W*int(A[K])
    return (t + int(((Z(a)[j]*Z(b)[K-j] % p) @ g[even] % p) @ w)) % p


def coincidence(N, D, K, p):
    left = sum(binom(N, j, p)*binom(N, K-j, p)*binom(D, j, p)*binom(D, K-j, p)
               for j in range(1, K, 2))
    return left % p, (-1)**(K//2)*binom(N, K, p)*binom(D, K//2, p) % p


def value(digits, p):
    return sum(v*p**i for i, v in enumerate(digits))


def run(p, m):
    q, d = p**m, (p - 1)//2
    B = binom_table(p, q)
    I = I_closed(p, m, B)
    count = [0, 0, 0]
    for s in range(1, m):
        P, Q = p**s, p**(m - s)
        f, e, eps = (P - 1)//2, (Q - 1)//2, (-1)**((P - 1)//2)
        runs = [value(t, p) for t in itertools.product(range(d, p), repeat=s)]
        for b in runs:                                  # Section 1
            for x in range(0, e + 1, max(1, e//4)):
                for y in range(0, Q, max(1, Q//6)):
                    if b == P - 1 and y > e:
                        continue
                    left, right = coincidence((P - 1)*Q + x, b*Q + y, q - Q, p)
                    c = binom(b, f, p)
                    assert 2*left % p == (binom(2*b, P - 1, p) - eps*c) % p
                    assert right == eps*c % p and left != right
                    count[0] += 1
        for b in runs:                                  # Section 2
            for a in itertools.product((0, d), repeat=m - s):
                if b <= f or not any(a):
                    continue
                h, n0 = b - f, value([d + x for x in a], p)
                N, K = (P - 1)*Q + n0, (P - 1)*Q + value([2*x for x in a], p)
                want = -2*binom(b, h, p)**2*(1 + 2*(h % 2 == 0)) % p
                assert want and moment(N, b*Q, K, 2*h*Q, p, q, B, I) == want
                count[1] += 1
        for R in runs_below(p, d, m - s):               # Section 3, all point digits maximal
            zero = True
            choices = [range(x - d, d + 1) for x in R]
            for t in itertools.product(*choices):
                b, top = value(t, p), value(R, p)
                T = (-1)**b*binom(top, b, p) % p
                g = binom(top, 2*b, p)
                want = 2*(T*T - eps*T + 4*g) % p
                N, D = (P - 1)*Q, (P - 1)*Q + top
                assert moment(N, D, N, N + 2*b, p, q, B, I) == want
                zero = zero and want == 0
                count[2] += 1
            assert not zero
    print(f"q={p}^{m}", "checked", count, flush=True)


def runs_below(p, d, n):
    for t in itertools.product(range(d, p), repeat=n):
        if max(t) > d and min(t) < 2*d:
            yield t


if __name__ == "__main__":
    for order in ((5, 2), (7, 2), (11, 2), (13, 2), (17, 2), (5, 3)):
        run(*order)
