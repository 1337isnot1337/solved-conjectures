"""Verify endpoint identity and exact finite CRT-cycle means (not a theorem verifier)."""
from math import gcd, isqrt

def upper(n, p):
    return int(2 * (n % p) > p)

ps = [p for p in range(3, 100, 2) if all(p % d for d in range(2, isqrt(p)+1))]
checks = 0
for p in ps:
    for n in range(1, 10001):
        assert upper(n,p)-upper(n-1,p) == int((2*n-1)%p == 0)-int(n%p == 0)
        checks += 1
    assert sum(upper(n,p) for n in range(p)) == (p-1)//2
for M in (3*5, 3*5*7, 3*5*7*11):
    for a in (-1,0):
        for p in ps:
            if gcd(p,M) != 1:
                continue
            for q in ps:
                if q<=p or gcd(q,M)!=1:
                    continue
                fp = p-1
                fq = q-1
                assert sum((2*p*upper(a+t*M,p)-fp)*(2*q*upper(a+t*M,q)-fq)
                           for t in range(p*q)) == 0
                checks += 1
print(f"{checks} exact checks passed")
