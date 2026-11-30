"""Numerical sanity checks for exact Fourier identities in the proof."""

from cmath import exp
from math import isclose, pi
from random import Random


def main():
    rng = Random(65710)
    rows = 0
    for _ in range(350):
        n = rng.randrange(3, 50)
        w = [rng.randrange(50) for _ in range(n)]
        if not sum(w):
            continue
        p = [x/sum(w) for x in w]
        roots = [exp(2j*pi*k/n) for k in range(n)]
        a = [sum(p[x]*roots[k*x % n] for x in range(n))
             for k in range(n)]
        v_sum = 0.0
        for k in range(n):
            ys = [(a[k]*roots[-k*x % n]).real for x in range(n)]
            mean = sum(p[x]*ys[x] for x in range(n))
            var = sum(p[x]*(ys[x]-mean)**2 for x in range(n))
            pred = abs(a[k])**2/2
            pred += (a[k]**2*a[2*k % n].conjugate()).real/2 - abs(a[k])**4
            assert isclose(var, pred, rel_tol=0, abs_tol=1e-12)
            if max(abs(a[k]), abs(a[2*k % n])) <= 0.25:
                assert var + 1e-12 >= abs(a[k])**2/4
            v_sum += var
            rows += 1
        laws = [[n*(p[(x+d) % n]+p[(x-d) % n])/2 for d in range(n)]
                for x in range(n)]
        mean = [sum(p[x]*laws[x][d] for x in range(n)) for d in range(n)]
        row_var = sum(p[x]*sum((a0-b0)**2 for a0, b0 in zip(laws[x],mean))/n
                      for x in range(n))
        assert isclose(v_sum, row_var, rel_tol=0, abs_tol=1e-12)
    print(f"{rows} Fourier variance rows and 350 Parseval inventories")


if __name__ == "__main__":
    main()
