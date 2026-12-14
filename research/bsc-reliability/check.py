"""Finite cross-checks for PROOF.md. Python 3.12+, standard library only."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, fsum, log2, sqrt


def divergence(x, y):
    return fsum(a * log2(a / b) for a, b in ((x, y), (1-x, 1-y)) if a)


def scalar():
    for j in range(1, 32):
        t = F(j, 64)
        q = 2*t*(1-t)
        p = t*t/(1-q)
        c = F(1, 2)-p
        assert p+c*q == t
        for i in range(65):
            v = F(i, 64)
            r = p+c*v
            b = v*v/(4*r*(1-r))-v/2
            assert b-q*(v-q)/(2*(1-q)) == (
                (r-t)**2/(1-2*t)**2 * (t*t/r+(1-t)**2/(1-r))
            )
            lam = float(c*(1-q)/q)*log2((1-p)/p)
            assert divergence(r, p) <= divergence(t, p)+lam*float(b)+1e-12


def check_shells(code, n, p):
    # Enumerate outputs independently of the binomial formula.
    m = len(code)
    z = 2*sqrt(p*(1-p))
    likelihood = [p**j*(1-p)**(n-j) for j in range(n+1)]
    edges = [((a ^ b).bit_count()) for a, b in combinations(code, 2)]
    assert all(d % 2 == 0 for d in edges)
    energy = 2*fsum(z**d for d in edges)/m
    tie_mass = 2*fsum(z**d*comb(d, d//2)/2**d for d in edges)/m
    assert tie_mass >= energy/sqrt(2*n)-1e-13
    total = charged = error = 0.0
    for y in range(2**n):
        shells = [[] for _ in range(n+1)]
        for a in code:
            shells[(a ^ y).bit_count()].append(a)
        error += (fsum(len(s)*w for s, w in zip(shells, likelihood))
                  - max(w for s, w in zip(shells, likelihood) if s))/m
        for s, w in zip(shells, likelihood):
            k = len(s)
            if k < 2:
                continue
            total += k*(k-1)*w/m
            charged += (k-1)*w/m
            # Compare the two distance sums using a separate triple count.
            pairs = sum((a ^ b).bit_count() for a in s for b in s if a != b)
            triples = sum((b ^ c).bit_count() for a in s for b in s if b != a
                          for c in s if c != a)
            assert triples == (k-2)*pairs
    assert abs(total-tie_mass) < 1e-12
    assert charged <= error+1e-12
    assert error <= energy/2+1e-12


def walk(n, k, t):
    # Poissonize a direct enumeration of the first two stops. The key is
    # (first hitting site or 0, displacement since the latest reset).
    from collections import defaultdict
    from math import exp

    endpoint = [0.] * (1 << n)
    current = {(0, 0): 1.}
    no_hit_return = 0.
    poisson = exp(-n*t)
    for step in range(100):
        no_hit_return += poisson*current.get((0, 0), 0.)
        after = defaultdict(float)
        for (first, delta), prob in current.items():
            endpoint[first ^ delta] += prob*poisson
            for bit in range(n):
                new = delta ^ (1 << bit)
                if new.bit_count() < k:
                    after[first, new] += prob/n
                elif not first:
                    after[new, 0] += prob/n
        current = after
        poisson *= n*t/(step+1)
    assert poisson < 1e-20
    assert abs(endpoint[0]-no_hit_return) < 1e-13
    z = exp(-2*t)
    volume = sum(comb(n, j) for j in range(k))
    assert fsum(endpoint) <= (1+n*t)*volume*((1+z)/2)**n+1e-12
    for u in range(1 << n):
        f = fsum(prob*(-1)**((v & u).bit_count())
                 for v, prob in enumerate(endpoint))
        assert f <= z**u.bit_count()+1e-12



def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    scalar()
    count = 0
    for m in range(2, 9):
        for words in combinations(range(8), m):
            code = [2*x+(x.bit_count() % 2) for x in words]
            for p in (0.01, 0.1, 0.4):
                check_shells(code, 4, p)
                count += 1
    runs = 0
    for n in range(2, 7):
        for k in range(1, 1+n//2):
            for t in (0.1, 0.5, 1.5):
                walk(n, k, t)
                runs += 1
    print(f"Passed 2015 scalar, {count} code/channel and {runs} walk checks.")


if __name__ == "__main__":
    main()
