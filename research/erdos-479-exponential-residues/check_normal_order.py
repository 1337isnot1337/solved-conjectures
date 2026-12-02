"""Compare exact semiprime counts with a direct scan on a sample interval."""

from math import isqrt
from statistics import mean, pvariance


def primes(limit):
    s = bytearray(b"\x01") * (limit + 1)
    s[:2] = b"\x00\x00"
    for i in range(2, isqrt(limit) + 1):
        if s[i]:
            s[i * i :: i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i, ok in enumerate(s) if ok]


def run(x, pmax, qmin, qmax):
    P = [p for p in primes(pmax) if p > 2]
    Q = [q for q in primes(qmax) if q > qmin]
    counts = [0] * x
    for p in P:
        for q in Q:
            n = p * q
            r = pow(2, n, n)
            for at in range((r - x) % n, x, n):
                counts[at] += 1
    pred = sum((1 / p for p in P)) * sum((1 / q for q in Q))
    exact = sum(
        (
            1
            for k in range(x, x + 1500)
            for p in P
            for q in Q
            if (pow(2, p * q, p * q) - k) % (p * q) == 0
        )
    )
    assert sum(counts[:1500]) == exact
    print(x, P, (qmin, qmax), mean(counts), pred, pvariance(counts))


if __name__ == "__main__":
    run(100000, 19, 23, 113)
    run(1000000, 41, 53, 271)
