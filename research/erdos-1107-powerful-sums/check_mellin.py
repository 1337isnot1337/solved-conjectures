"""Check the split-field Gauss product identity in finite cyclotomic specializations."""

from math import isqrt, prod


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


def specialization(p, degrees):
    order = p-1
    assert order % prod(degrees) == 0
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
    indices = [k for a in degrees for k in range(0, order, order//a)]
    indices.remove(0)  # Pair one untwisted Gauss factor with its dual.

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

    c = -pow(prod(pow(a, a, p) for a in degrees), -1, p) % p
    for t in units:
        if len(degrees) == 1:
            affine = 1 + sum(psi[(u+t*pow(u, degrees[0], p)) % p] for u in units)
        else:
            a, b = degrees
            affine = -1 + sum(psi[(u+v+t*pow(u, a, p)*pow(v, b, p)) % p]
                              for u in units for v in units)
        arg = c*pow(t, -1, p) % p
        assert (denominator*affine - p*kloosterman[log[arg]]) % ell == 0
    return order


if __name__ == "__main__":
    cases = ((13, 3), (41, 4), (31, 5), (43, 6))
    total = sum(specialization(p, (r+1, r)) for p, r in cases)
    single = sum(specialization(p, (r+1,)) for p, r in cases)
    print(f"Matched {total} two-variable and {single} one-variable sums "
          "with their Kloosterman formulas in four split fields.")
