"""Replay the forced-factor diagnostic on primes below 8500."""

from math import gcd, isqrt


def factor(n):
    f = {}
    for i in range(2, isqrt(n) + 1):
        while n % i == 0:
            f[i] = f.get(i, 0) + 1
            n //= i
        if i * i > n:
            break
    if n > 1:
        f[n] = 1
    return f


def saturate(k, d):
    m = d
    path = [m]
    while True:
        f = factor(m)
        for p, e in f.items():
            if p == 2:
                if k % 2**e:
                    return (path, "2 bound")
            elif pow(k, p - 1, p**e) != 1:
                return (path, "valuation")
        odd = m // 2 ** f.get(2, 0)
        if odd == 1:
            return (path, "unit")
        B = pow(2, m, odd)
        z = 1
        r = None
        for i in range(odd):
            if z == k % odd and r is None:
                r = i
            z = z * B % odd
            if z == 1:
                L = i + 1
                break
        if r is None:
            return (path, "no log")
        g = gcd(L, r)
        if g == 1:
            return (path, "unit")
        m *= g
        path.append(m)


if __name__ == "__main__":
    for k in (3, -3, 6):
        best = {}
        for p in range(3, 8500, 2):
            if factor(p) != {p: 1}:
                continue
            path, why = saturate(k, p)
            key = (len(path), why)
            if key not in best:
                best[key] = (p, path)
        print(k, sorted(best.items(), key=lambda b: b[0], reverse=True)[:5])
