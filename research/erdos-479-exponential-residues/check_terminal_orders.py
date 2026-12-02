"""Check six bounded examples of the terminal-order construction."""

from math import gcd, lcm
from check_prime_cores import local_class, join, primes
from math import isqrt


def factorint(n):
    f = {}
    i = 2
    while i * i <= n:
        while n % i == 0:
            f[i] = f.get(i, 0) + 1
            n //= i
        i += 1 if i == 2 else 2
    if n > 1:
        f[n] = 1
    return f


def isprime(n):
    return n > 1 and all((n % i for i in range(2, isqrt(n) + 1)))


def n_order(x, t):
    d = t - 1
    for l in factorint(d):
        while d % l == 0 and pow(x, d // l, t) == 1:
            d //= l
    return d


if __name__ == "__main__":
    for k in (3, -3, 18, -18, 12, 2**11 * 3**9):
        v = (abs(k) & -abs(k)).bit_length() - 1
        s = 1 if v % 2 == 0 else 2
        sqf = -1 if k < 0 else 1
        for l, e in factorint(2**s * abs(k)).items():
            if e % 2:
                sqf *= l
        F = abs(sqf if sqf % 4 == 1 else 4 * sqf)
        m, a, H, last = (1, 1, lcm(F, 2), 2)
        for step in range(3):
            for p in primes(800):
                if p <= last or 2 * k * H % p == 0:
                    continue
                local = local_class(pow(2, s * m, p), k, p)
                if local is None:
                    continue
                both = join(a * pow(p, -1, H), H, *local)
                if both is None:
                    continue
                m *= p
                last = p
                a, H = both
                break
            else:
                raise ValueError("no small prime")
        for z in range(20000):
            t = int(a + z * H)
            if t <= last or not isprime(t) or k % t == 0:
                continue
            x = pow(2, s * m, t) * pow(k, -1, t) % t
            order = int(n_order(x, t))
            if gcd(order, 2 * 3 * 5 * 7 * 11) == 1 and order > 1:
                n = s * m * t
                assert pow(2, n, s * m) == k % (s * m) and pow(2, n, t) != k % t
                assert m * t % F == 1 and pow(sqf, (t - 1) // 2, t) == 1
                print(k, s, m, a, H, t, order, factorint(order))
                break
        else:
            raise ValueError("no small terminal")
