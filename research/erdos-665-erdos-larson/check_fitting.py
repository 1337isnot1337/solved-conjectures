from math import isqrt
from collections import Counter
from functools import lru_cache

pmax = 10003
table = bytearray([1]) * (pmax + 1)
table[:2] = bytes(2)
for i in range(2, isqrt(pmax) + 1):
    if table[i]:
        table[i * i :: i] = bytes((pmax - i * i) // i + 1)
primes = [i for i in range(pmax + 1) if table[i]]


def factors(n):
    f = {}
    for p in primes:
        if p * p > n:
            break
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
    if n > 1:
        f[n] = 1
    return f


c = Counter()
for n in range(2, 10001):
    V = n * n + n + 1
    ff = factors(V)
    nf = factors(n)
    if max(ff.values()) > 1:
        continue
    c["squarefree"] += 1
    br = n % 4 in (0, 3) or all(p % 4 != 3 or a % 2 == 0 for p, a in nf.items())

    def obstructed(ell):
        odd = (ell - 1) // ((ell - 1) & -(ell - 1))
        return any(a == 1 and pow(p, odd, ell) != 1 for p, a in nf.items())

    if any(obstructed(ell) and all((r - 1) % ell for r in ff) for ell in ff):
        c["excluded"] += 1
        c["survived BRC but excluded"] += br
        assert len(nf) > 1
    for ell in ff:
        for r in ff:
            if (r - 1) % ell:
                continue
            t = V // (ell * r)
            assert V % (ell**2) == ell * t % (ell**2) and V % t == 0
            c["complementary links"] += 1
print(c)
