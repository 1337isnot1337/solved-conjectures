"""Exact integer cross-checks for the root-count note. Run without -O."""
from itertools import product, zip_longest
from math import comb, gcd, prod


# Coefficients are in ascending order. A tuple (d, a) denotes x**d + a.
def expand(scale, shift, factors):
    p = [0]*shift + [scale]
    for d, a in factors:
        old = p
        p = [a*c for c in old] + [0]*d
        for j, c in enumerate(old):
            p[j+d] += c
    return p


def difference(f, g):
    return [a-b for a, b in zip_longest(f, g, fillvalue=0)]


def primitive(f):
    while f and not f[-1]:
        f.pop()
    divisor = gcd(*f)
    return [c // divisor for c in f]


def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def positive_count(coefficients):
    """Sturm chain. Only positive rescalings, including in pseudo-division."""
    a = primitive(coefficients[:])
    assert a
    a = a[next(i for i, c in enumerate(a) if c):]
    b = primitive([i*a[i] for i in range(1, len(a))])
    chain = [a]
    while b:
        chain.append(b)
        r = a[:]
        while len(r) >= len(b):
            lead = r[-1] if b[-1] > 0 else -r[-1]
            r = [c*abs(b[-1]) for c in r]
            for i, v in enumerate(b, len(r)-len(b)):
                r[i] -= lead*v
            r = primitive(r)
        a, b = b, [-v for v in r]
    return variations(f[0] for f in chain) - variations(f[-1] for f in chain)


def sharp(p):
    left, right = [], []
    for j in range(p):
        d = 16**(p-1-j)
        m = 1 if j == 0 else 2 * 16**j
        (left if j % 2 == 0 else right).extend([d]*m)

    def side(bases, opposite, scalar):
        return expand(scalar * 2**len(opposite), sum(opposite),
                      [(2*d, 1) for d in bases])

    return positive_count(difference(side(left, right, 1), side(right, left, 2)))


def unit_binomials():
    """Integer exponent shifts, equal degrees and exact rational sign witnesses."""
    n, M, L = 3, 3, 8
    b = [L*M**(n-i)*(M+1)**i for i in range(n+1)]
    a = [v + (-1)**(n-i)*comb(n, i) for i, v in enumerate(b)]
    assert a == [215, 291, 381, 513] and b == [216, 288, 384, 512]
    assert sum(a) == sum(b) and len(set(a+b)) == 2*(n+1)
    for gaps in (a, b):
        sums = {0}
        for d in gaps:
            sums |= {s+d for s in sums}
        assert len(sums) == 2**(n+1)
    for s, sign in ((6, 1), (7, -1), (8, 1)):
        q = 2**s

        def cleared(gaps):
            return prod(q**d + (q-1)**d for d in gaps)

        assert sign*(cleared(a) - cleared(b)) > 0


def main():
    unit_binomials()
    print("Unit-binomial degree, subset-sum and rational sign checks passed.")
    for p in (1, 2):
        assert sharp(p) == 2*p

    # Chain, unrestricted first jump, large nonintegral second jump.
    cases = 0
    for gaps in ((1, 2, 4, 8), (2, 3, 6, 12), (1, 2, 7, 14)):
        for a, b, c, d in product((1, 3), repeat=4):
            g, h, i, j = gaps
            diff = difference(expand(1, 0, [(g, a)]*2 + [(i, c)]),
                              expand(3, 1, [(h, b), (j, d)]))
            assert positive_count(diff) <= 8
            cases += 1

    # A common positive root, an extra positive pole and a complex pair.
    f = difference(expand(1, 0, [(2, -1)]*2 + [(4, 1)] + [(1, 1)]*3),
                   expand(1, 0, [(2, -1), (2, -4), (1, 3)]))
    assert positive_count(f) <= 2*2 + 3*4
    assert sum(f) == 0

    # Check the clearing identity with arbitrary signs and both reflections.
    for a in (1, 2):
        for j in range(5):
            factors = [(2**j, -a)] + [(2**(j+s), a**(2**s)) for s in range(4-j)]
            assert expand(1, 0, factors) == expand(1, 0, [(16, -a**(2**(4-j)))])
    for signs in product((-1, 1), repeat=4):
        a, b, c, d = signs
        f = difference(expand(1, 0, [(1, a), (4, 2*c)]),
                       expand(1, 1, [(2, 3*b), (8, 4*d)]))
        count = positive_count(f) + positive_count([(-1)**i*c for i, c in enumerate(f)])
        assert count <= 2*(1+(2*3+3)*4)
        cases += 1
    print(f"Sharp examples p=1,2, {cases} two-product cases, pole and clearing checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This check requires assertions")
    main()
