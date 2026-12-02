from collections import Counter
from math import gcd
def divisor_count(n):
    p = 2
    result = 1
    while p * p <= n:
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        result *= exponent + 1
        p = 3 if p == 2 else p + 2
    return result * (2 if n > 1 else 1)


limit = 100000
tau = [0] * (limit + 1)
for a in range(1, limit + 1):
    for b in range(a, limit + 1, a):
        tau[b] += 1

branches = Counter()
for n in range(2, limit + 1):
    if gcd(n, 6) != 1:
        continue
    t = tau[n]
    f = (t & -t).bit_length() - 1
    if f % 2 == 0:
        k, p, branch = 2**f, 2, 'even f'
    elif t % 3 == 0:
        k, p, branch = 3 * 2**(f+1), 2, 'odd f, 3 divides tau'
    elif (n + t) % 3 == 0:
        k, p, branch = 1, 3, 'odd f, direct'
    else:
        k, p, branch = 8, 3, 'odd f, lift by eight'
    actual = k*n + int(divisor_count(k*n))
    assert actual % (k*p) == 0
    smaller = actual // (k*p)
    assert n/p <= smaller < n
    assert actual <= 6*t*(n+t)
    branches[branch] += 1
print(dict(branches), "coprime starts", sum(branches.values()), "limit", limit)
