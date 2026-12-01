"""Check the split-field Gauss product identity in finite cyclotomic specializations."""

from math import isqrt


def prime_factors(n):
    factors = []
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
    if n > 1:
        factors.append(n)
    return factors


def generator(prime):
    factors = prime_factors(prime-1)
    return next(g for g in range(2, prime)
                if all(pow(g, (prime-1)//d, prime) != 1 for d in factors))


def specialization(p, r):
    a, b, order = r+1, r, p-1
    assert order % (a*b) == 0
    step = p*order
    ell = 1 + step
    while prime_factors(ell) != [ell]:
        ell += step
    g = generator(ell)
    additive_root = pow(g, (ell-1)//p, ell)
    character_root = pow(g, (ell-1)//order, ell)
    psi = [pow(additive_root, x, ell) for x in range(p)]
    base = generator(p)
    units = [pow(base, k, p) for k in range(order)]
    log = {x: k for k, x in enumerate(units)}
    indices = sorted(set(range(0, order, order//a)) | set(range(0, order, order//b)))
    assert len(indices) == 2*r

    kloosterman = [1] + [0]*(order-1)
    denominator = 1
    for index in indices:
        row = [pow(character_root, index*k, ell)*psi[x] % ell
               for k, x in enumerate(units)]
        if index:
            denominator = denominator * sum(row) % ell
        updated = [0]*order
        for k, z in enumerate(kloosterman):
            for j, w in enumerate(row):
                updated[(k+j) % order] += z*w
        kloosterman = [z % ell for z in updated]

    c = -pow(pow(a, a, p)*pow(b, b, p), -1, p) % p
    for t in units:
        total = sum(psi[(u+v+t*pow(u, a, p)*pow(v, b, p)) % p]
                    for u in units for v in units)
        arg = c*pow(t, -1, p) % p
        assert (denominator*(total-1) - p*kloosterman[log[arg]]) % ell == 0
    return order


if __name__ == "__main__":
    total = sum(specialization(p, r) for p, r in ((13, 3), (41, 4), (31, 5), (43, 6)))
    print(f"Matched {total} torus sums with the Kloosterman formula in four split fields.")
