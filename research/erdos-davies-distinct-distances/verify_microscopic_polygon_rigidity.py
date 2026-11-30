"""Check finite instances of the arithmetic and spacing used in the proof."""

from math import gcd, pi, sin, sqrt


def least_odd_prime_divisor(n):
    while n % 2 == 0:
        n //= 2
    if n == 1:
        return None
    for p in range(3, int(sqrt(n)) + 1, 2):
        if n % p == 0:
            return p
    return n


def main():
    shifts = gaps = 0
    for n in range(8, 1001, 2):
        p = least_odd_prime_divisor(n)
        if p is None:
            q = t = n // 4
        else:
            q = p
            while n % (q*p) == 0:
                q *= p
            t = n // p
        assert n // gcd(n, t) >= 3
        assert 3*(q//2)*(n//q) >= n
        for k in range(n):
            assert (t % gcd(n, 2*k) == 0) == (k % q != 0)
            shifts += 1

    for n in range(200, 1001):
        d = [2*sin(pi*k/n) for k in range(n//2 + 1)]
        for k in range((n+99)//100, (49*n)//100 + 1):
            assert min(d[k]-d[k-1], d[k+1]-d[k]) > 4/(1000*n)
            gaps += 1
    print(f"{shifts} subgroup checks; {gaps} bulk spacing checks")


if __name__ == "__main__":
    main()
