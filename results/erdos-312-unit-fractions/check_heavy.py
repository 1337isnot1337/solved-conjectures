"""Exact moments for the two independent choices in heavy-primes.md."""

from fractions import Fraction as F
from math import isqrt, prod


def check(t, d, s):
    primes = []
    n = 2*t+1
    while len(primes) < t:
        if all(n % j for j in range(2, isqrt(n)+1)):
            primes.append(n)
        n += 2
    scales = [s]
    while 64*scales[-1] < t:
        scales.append(2*scales[-1])
    shares = [F(j+1, 8*2**j) for j in range(len(scales))]
    shares[-1] += 1-sum(shares)

    modulus = prod(primes)

    def total(h):
        return F(sum((modulus//p)*(p//h) for p in primes), modulus)

    mu = total(t)/2
    probs = [2*(1-mu)*b/total(h) for b, h in zip(shares, scales)]
    assert 0 < mu <= F(1, 2) and 0 < sum(probs) < F(1, 2)
    assert all(b*h/t <= theta <= 4*b*h/t
               for b, h, theta in zip(shares, scales, probs))
    # A dummy scale gives W = 0. Accumulate the moments of the actual
    # counts V + W separately for each conditional uniform distribution.
    probs.append(1-sum(probs))
    scales.append(primes[-1]+1)
    first = [0]*len(scales)
    second = [0]*len(scales)
    cross = [[0]*len(scales) for _ in scales]
    for p in primes:
        v = p//t
        assert v + p//s < p//d + 1
        f = modulus//p
        means = []
        for i, h in enumerate(scales):
            w = p//h
            # Four times the conditional mean squared plus four times
            # the variance, all multiplied by 3 to clear denominators.
            a = (v+w)*f
            means.append(a)
            first[i] += a
            second[i] += 3*a*a + (v*(v+2)+w*(w+2))*f*f
            if p in (primes[0], primes[-1]):
                counts = [x+y for x in range(v+1) for y in range(w+1)]
                assert 2*sum(counts) == len(counts)*(v+w)
                assert 12*sum(c*c for c in counts) == len(counts)*(
                    3*(v+w)**2 + v*(v+2) + w*(w+2))
        for i, a in enumerate(means):
            for j, b in enumerate(means):
                cross[i][j] += a*b
    assert sum(u*a for u, a in zip(probs, first)) == 2*modulus
    variance = (sum(u*b for u, b in zip(probs, second))
                - 3*sum(u*v*cross[i][j] for i, u in enumerate(probs)
                        for j, v in enumerate(probs)))/(12*modulus**2)
    assert F(1, 384*s) <= variance <= F(2, s)
    print(f"{t} primes, {len(shares)} scales, mean 1, variance times s {float(s*variance):.6f}")


if __name__ == "__main__":
    for case in [(257, 2, 4), (512, 3, 6), (1027, 2, 4)]:
        check(*case)
