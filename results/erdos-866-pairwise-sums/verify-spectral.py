"""Finite checks for the logarithmic bound in Erdős 866.

OpenAI Codex and Cinna Davis, 27 December 2026. Python 3.10 or later.
Exact small cases only. The asymptotic estimates are proved in the text.
"""

from itertools import combinations, product
from math import factorial, prod


def require(ok, message):
    if not ok:
        raise ValueError(message)


def labels(v):
    """Pairwise averages of the roots 2*x for x in v, in order."""
    return [x + y for x, y in combinations(v, 2)]


def allowed(v, x):
    return x not in v and all(x + y not in labels(v) for y in v)


def increments():
    """Test the exclusions and all labels of the augmented configuration."""
    tested = extended = 0
    values = range(-7, 10)
    for shifts in ((), (1,), (1, 2), (2, 5), (1, 2, 4)):
        sums = {sum(t) for k in range(len(shifts) + 1)
                for t in combinations(shifts, k)}
        require(len(sums) == 2**len(shifts), "initial subset sums")

        def visit(v, chosen):
            nonlocal tested, extended
            for x in values:
                w = v + (x,)
                good = allowed(v, x)
                # Check root and label distinctness directly.
                check = labels(w)
                tested += 1
                require(good == (len(set(w)) == len(w) and len(check) == len(set(check))), "increment exclusion")
                if not good:
                    continue
                if len(chosen) < 3:
                    visit(w, chosen + (x,))
                    continue
                a, b, h = chosen
                # u = 0, triple bases x and h, remaining label x+h.
                points = {0, a, b, a+b, h, h+a, h+b, x, x+a, x+b, x+h}
                require(set(check) <= {s + p for s in sums for p in points}, "labels of all new pairs")
                extended += 1

        visit((0,) + shifts, ())
    require(extended, "nonempty extensions")
    return tested, extended


# Gaussian integers represented as ordinary pairs. The group is Z/4Z.
G = range(4)
I = ((1, 0), (0, 1), (-1, 0), (0, -1))


def mul(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def scale(k, z):
    return k*z[0], k*z[1]


def total(terms):
    a = b = 0
    for x, y in terms:
        a += x
        b += y
    return a, b


def fourier(f):
    """Unnormalized transform on the cyclic group."""
    return [total(scale(f[x], I[-x*j % 4]) for x in G) for j in G]


def fourier2(f, i, j):
    return total(scale(f[a, b], I[(-a*i-b*j) % 4]) for a, b in product(G, repeat=2))


def analytic(f):
    mass = sum(f)
    r = [sum(f[x]*f[(x+a) % 4] for x in G) for a in G]
    p = {}
    w = {}
    for a, b in product(G, repeat=2):
        t = [f[x]*f[(x+a) % 4]*f[(x+b) % 4] for x in G]
        p[a, b] = sum(t)
        w[a, b] = sum(t[x]*f[(x+a+b) % 4] for x in G)
    A = fourier(f)
    s = [a*a + b*b for a, b in A]
    require(fourier(r) == [(value, 0) for value in s], "autocorrelation")
    for i, j in product(G, repeat=2):
        require(fourier2(p, i, j) == mul(A[i], mul(A[j], A[(-i-j) % 4])), "triple transform")
        right = total(mul(mul(A[(l-i-j) % 4], A[l]), mul(A[(i-l) % 4], A[(j-l) % 4]))
                      for l in G)
        require(scale(4, fourier2(w, i, j)) == right, "square transform")

    for cutoff in set(s):
        b = [k if k <= cutoff else 0 for k in s]
        v = sum(k*k for k in b)
        # H and U use the inverse exponential without division.
        H = [total(scale(b[j], mul(A[j], I[x*j % 4])) for j in G) for x in G]
        require(all(y == 0 for _, y in H), "real inverse transform")
        require(sum(f[x]*H[x][0] for x in G) == v, "spectral inner product")
        require(v*v <= mass*sum(f[x]*H[x][0]**2 for x in G), "weighted Cauchy inequality")
        U = [x for x, _ in fourier(b)]   # b is even
        for h in (2, 3):
            moment = sum(x**(2*h) for x in U)
            require(moment <= 4*sum(r[x]*U[x]**(2*h-1) for x in G), "intermediate moment upper bound")
            if v > (h-1)*cutoff**2:
                require(moment >= 4*factorial(h)*prod(v-j*cutoff**2 for j in range(h)), "intermediate moment lower bound")

    norm = sum(x*x for x in f)
    require(sum(x*x for x in w.values()) <= norm**4, "norm of full cube")
    # Apply the last lower bound in the proof to 4*f/mass.
    require(512*4**4*norm*sum(w[key]*p[key] for key in p) >= mass**9, "truncation lower bound")


def main():
    tested, extended = increments()
    print("Increment tests and full extensions", tested, extended)
    cases = 0
    for f in product(range(4), repeat=4):
        if any(f):
            analytic(f)
            cases += 1
    print("Nonzero weights checked on the cyclic group of order four", cases)


if __name__ == "__main__":
    main()
