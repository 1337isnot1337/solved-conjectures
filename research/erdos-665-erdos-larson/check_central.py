from math import isqrt


def factorint(n):
    factors = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        factors[n] = 1
    return factors


def primerange(a, b):
    return (n for n in range(a, b) if len(factorint(n)) == 1 and n in factorint(n))


from collections import Counter


def certificate(n, a):
    factors = [p for p, e in factorint(n).items() if e % 2]
    witnesses = {}
    for l in factorint(n - a):
        if l == 2:
            continue
        p = next(
            (p for p in factors if p != l and pow(p, (l - 1) // 2, l) == l - 1), None
        )
        if p is None:
            return None
        witnesses[l] = p
    return witnesses


hits = Counter()
examples = {}
for n in range(3, 30001):
    a = int(n % 2 == 0)
    c = certificate(n, a)
    if c is not None:
        hits[a] += 1
        if a not in examples and n % 4 == (0 if a else 3) and len(c) >= 2:
            examples[a] = (n, c)
print(hits, examples)
for p in primerange(3, 200):
    for e in range(1, 5):
        assert certificate(p**e, 0) is None
