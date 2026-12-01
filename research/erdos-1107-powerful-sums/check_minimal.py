"""Check the restricted prime-power transform against a direct primal count."""

from itertools import product

from check_dual import value


def avoids_zero_subsums(residues, prime):
    reached = {0}
    for residue in residues:
        if -residue % prime in reached:
            return False
        reached |= {(x+residue) % prime for x in reached}
    return True


def minimal_contacts(q, p, r, dual):
    if any(a % p == 0 or b % p == 0 for a, b in dual):
        return 0
    inverse = pow(value(*dual[-1], r, q), -1, q)
    roots = [[z for z in range(1, q)
              if pow(z, 2*r, q) == value(a, b, r, q)*inverse % q]
             for a, b in dual[:-1]]
    return sum((1+sum(z)) % q == 0 and avoids_zero_subsums(z, p)
               for z in product(*roots))


def direct_transform(q, p, r, dual):
    # The answer is integral by common unit scaling, so one large exact
    # cyclotomic specialization recovers the signed value uniquely.
    base = 2
    bound = (q-q//p)**(2*len(dual))
    while (modulus := sum(base**(j*(q//p)) for j in range(p))) <= 2*bound:
        base *= 2
    psi = [pow(base, j, modulus) for j in range(q)]
    units = [x for x in range(q) if x % p]
    histograms = {}
    for a, b in dual:
        if (a, b) in histograms:
            continue
        histogram = [0]*q
        for u in units:
            for v in units:
                histogram[value(u, v, r, q)] += psi[(a*u+b*v) % q]
        histograms[a, b] = [val % modulus for val in histogram]

    # Record every subset sum of the prefix modulo p and its full sum modulo q.
    # On completing a zero sum, a zero subsum containing the final row has a
    # complementary zero subsum in that prefix.
    states = {(frozenset([0]), 0): 1}
    for row in dual[:-1]:
        nxt = {}
        for (reached, total), weight in states.items():
            for z in units:
                if -z % p in reached:
                    continue
                updated = reached | {(v+z) % p for v in reached}
                key = (updated, (total+z) % q)
                nxt[key] = (nxt.get(key, 0) + weight*histograms[row][z]) % modulus
        states = nxt
    result = sum(weight*histograms[dual[-1]][-total % q]
                 for (_, total), weight in states.items()) % modulus
    return result if 2*result <= modulus else result-modulus


def main():
    cases = lost = nonzero = 0
    for p, h, r in ((5, 2, 3), (5, 3, 3), (7, 2, 4), (7, 3, 4)):
        q = p**h
        for weights in ([1]*r+[r], [1]*(r-1)+[2, r+1]):
            base = [(1, t*t) for t in weights]
            for shift in (0, q//p, 1):
                dual = [(1+shift, base[0][1]), *base[1:]]
                old = minimal_contacts(q//p, p, r, dual)
                new = minimal_contacts(q, p, r, dual)
                symbol = pow(pow(2*(r+1), r+1, p), (p-1)//2, p)
                sign = -1 if h % 2 and symbol == p-1 else 1
                expected = sign*q**r*(q*new-(q//p)*old)
                actual = direct_transform(q, p, r, dual)
                assert actual == expected, (p, h, r, dual, actual, expected)
                cases += 1
                lost += old > new
                nonzero += actual != 0
    assert 0 < lost < nonzero < cases
    print(f"Matched {cases} minimal-fibre transforms, {nonzero} nonzero, "
          f"including {lost} with a contact lost at the last digit.")


if __name__ == "__main__":
    main()
