"""Check prime-square stationary phase independently using finite histograms."""

from collections import Counter
from itertools import product


def value(u, v, r, modulus):
    return pow(u, r + 1, modulus) * pow(v, r, modulus) % modulus


def brute_fibre(prime, r, target, dual):
    modulus = prime ** 2
    units = [x for x in range(modulus) if x % prime]
    counts = {(0, 0): 1}
    for a, b in dual:
        pair = Counter((value(u, v, r, modulus), (a*u + b*v) % modulus)
                       for u in units for v in units)
        result = Counter()
        for (w, phase), mass in counts.items():
            for (z, shift), multiplicity in pair.items():
                result[(w+z) % modulus, (phase+shift) % modulus] += mass * multiplicity
        counts = result
    return [counts.get((target % modulus, phase), 0) for phase in range(modulus)]


def stationary_fibre(prime, r, target, dual):
    modulus = prime ** 2
    phases = Counter()
    for multiplier in range(1, prime):
        pairs = []
        for a, b in dual:
            pairs.append([(u, v) for u in range(1, prime) for v in range(1, prime)
                          if (multiplier*(r+1)*pow(u*v, r, prime) - a) % prime == 0
                          and (multiplier*r*pow(u, r+1, prime)*pow(v, r-1, prime) - b) % prime == 0])
        for point in product(*pairs):
            total = sum(value(u, v, r, modulus) for u, v in point)
            if (target - total) % prime:
                continue
            # Correct the first variable by a multiple of p to reach the target mod p^2.
            u, v = point[0]
            derivative = (r+1)*pow(u*v, r, prime)
            shift = (target-total) * pow(derivative, -1, prime)
            phase = sum(a*u + b*v for (a, b), (u, v) in zip(dual, point))
            phases[(phase + dual[0][0]*shift) % modulus] += prime ** (2*len(dual)-1)
    return [phases[i] for i in range(modulus)]


def vanishes(coefficients, p):
    # Divisibility in Z[T] by Phi_{p^2}(T) is constancy on each class mod p.
    return all(coefficients[i] == coefficients[i % p] for i in range(p*p))


def contact_count(q, p, r, dual):
    if any(a % p == 0 or b % p == 0 for a, b in dual):
        return 0
    weights = [pow(a, r+1, q)*pow(b, r, q) % q for a, b in dual]
    inverse = pow(weights[-1], -1, q)
    roots = [[z for z in range(1, q) if pow(z, 2*r, q) == w*inverse % q]
             for w in weights[:-1]]
    return sum((1 + sum(z)) % q == 0 for z in product(*roots))


def exact_cone_transform(q, p, r, dual):
    # The transform is an integer by unit dilation of the homogeneous fibre.
    # Evaluate at a formal primitive root specialized modulo Phi_q(base).
    # If the modulus exceeds twice the number of tuples, the signed residue
    # determines that integer exactly. Primality of the modulus is unnecessary.
    bound = (q - q//p)**(2*len(dual))
    base = 2
    while (modulus := sum(base**(j*(q//p)) for j in range(p))) <= 2*bound:
        base *= 2
    roots = [pow(base, j, modulus) for j in range(q)]
    units = [x for x in range(q) if x % p]
    pairs = {}
    counts = [1] + [0]*(q-1)
    for a, b in dual:
        if (a, b) not in pairs:
            histogram = [0]*q
            for u in units:
                for v in units:
                    histogram[value(u, v, r, q)] += roots[(a*u + b*v) % q]
            pairs[a, b] = [(i, w % modulus) for i, w in enumerate(histogram) if w]
        total = [0]*q
        for i, weight in enumerate(counts):
            for j, factor in pairs[a, b]:
                total[(i+j) % q] += weight*factor
        counts = [x % modulus for x in total]
    return counts[0] if counts[0] <= modulus//2 else counts[0]-modulus


def check_cone():
    cases = nonzero = strict = signed = 0
    for p, h, r in ((5, 2, 3), (3, 3, 4), (3, 4, 4), (5, 3, 8), (7, 3, 4)):
        q = p**h
        # Use one exact contact and perturb it at successive p-adic digits.
        values = [1]*r + [-r]
        assert len(values) == r+1 and sum(values) == 0 and all(w % p for w in values)
        base = [(r+1, r*w*w) for w in values]
        shifts = (0, p, q//p, 1) if h < 4 else (0, q//p)
        for shift in shifts:
            dual = [(base[0][0]+shift, base[0][1]), *base[1:]]
            small = contact_count(q//p, p, r, dual)
            large = contact_count(q, p, r, dual)
            sign = 1
            if h % 2:
                legendre = pow(pow(2*(r+1), r+1, p), (p-1)//2, p)
                sign = 1 if legendre == 1 else -1
            expected = sign * q**r * (q*large - (q//p)*small)
            actual = exact_cone_transform(q, p, r, dual)
            assert actual == expected, (p, h, r, dual, actual, expected)
            nonzero += actual != 0
            strict += small > large
            signed += (sign == -1 and actual != 0)
            cases += 1
    assert strict and nonzero and signed
    print(f"Matched {cases} cone transforms, including {strict} with lost contacts "
          f"at the last digit and {signed} with a nontrivial Gauss sign.")


def check_pairings():
    cases = equal = 0
    for p, r in ((5, 3), (7, 4), (13, 3)):
        ratios = [(h, k) for h in range(1, p) for k in range(1, p)
                  if value(h, k, r, p) == p-1]
        for a, b in ((1, 1), (2, 1), (1, 2), (p-1, p-1)):
            for c, e in ((a, b), (1, p-1), (2, 3)):
                nh = sum((a+h*c) % p == 0 for h, _ in ratios)
                nl = sum((b+k*e) % p == 0 for _, k in ratios)
                same = value(a, b, r, p) == value(c, e, r, p)
                expected = p*p*same - p*(nh+nl) + p-1
                assert exact_cone_transform(p, p, r, [(a, b), (c, e)]) == expected
                equal += same
                cases += 1
    assert 0 < equal < cases
    print(f"Matched {cases} pairing transforms, including {equal} equal monomial values.")


def main():
    p, r = 5, 3
    duals = [[(4, 3)]*4, [(4, 3)]*3+[(4, 1)], [(4, 3)]*3+[(0, 3)]]
    cases = nonzero = 0
    for dual in duals:
        for n in (1, 4, 6, 9):
            actual = brute_fibre(p, r, n, dual)
            expected = stationary_fibre(p, r, n, dual)
            assert vanishes([x-y for x, y in zip(actual, expected)], p)
            assert vanishes([mass if phase % p == 0 else 0
                             for phase, mass in enumerate(actual)], p)
            if dual != duals[0]:
                assert vanishes(actual, p)
            nonzero += not vanishes(actual, p)
            cases += 1
    assert nonzero > 0
    print(f"Matched {cases} fibre transforms exactly, including {nonzero} nonzero transforms.")


if __name__ == "__main__":
    main()
    check_cone()
    check_pairings()
