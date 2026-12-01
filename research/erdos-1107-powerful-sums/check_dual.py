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
