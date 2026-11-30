"""Exact checks of the averaging and defective-stencil steps."""

from fractions import Fraction
from random import Random


def main():
    rng = Random(65706)
    rows = 0
    for K in range(11, 111):
        mass = [rng.randrange(1, 1000) for _ in range(K)]
        arr = [Fraction(rng.randrange(-100, 100), 7) for _ in range(K)]
        mean = Fraction(sum(mass), K)
        for k in range(K):
            assert sum(mass[(i+k) % K] + mass[(i-k) % K]
                       for i in range(K)) == 2*K*mean
        for i in range(K):
            parity = [j for j in range(K) if K % 2 or j % 2 == i % 2]
            avg = Fraction(sum(mass[j] for j in parity), len(parity))
            assert sum(mass[(i+2*k) % K] for k in range(K)) == K*avg
        good = set(range(K)) - set(rng.sample(range(K), K//10))
        for i in good:
            for k in range(K):
                idx = [(i+v*k) % K for v in (-2,-1,0,1,2)]
                if not all(j in good for j in idx):
                    continue
                a,b,c,d,e = [arr[j] for j in idx]
                err0, err1 = 2*c+b+d, 2*c+a+e
                err2, err3 = 2*b+a+c, 2*d+c+e
                assert err1 + 2*err0 - err2 - err3 == 4*c
                rows += 1
    print(f"{rows} admissible exact stencils; all cyclic mass averages passed")


if __name__ == "__main__":
    main()
