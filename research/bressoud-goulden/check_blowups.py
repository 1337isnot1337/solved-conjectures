"""Exact coefficient check for cyclic triples of transitive tournaments, orders < 100."""
from itertools import accumulate
from math import factorial
from operator import add, sub


def verify(bound=100):
    layers = {}
    cases = 0
    coeffs = 0
    for c in range(bound):
        layers[c] = {}
        for b in range(min(c + 1, bound - c)):
            for a in range(min(b + 1, bound - c - b)):
                parts = a, b, c
                n = a + b + c
                if not n:
                    layers[c][parts] = [1]
                    continue
                degree = n * (n - 1) // 2
                length = degree // 2 + 1
                delta = [0] * length
                for i, size in enumerate(parts):
                    if not size:
                        continue
                    child = list(parts)
                    child[i] -= 1
                    key = tuple(sorted(child))
                    half = layers[key[-1]][key]
                    old_degree = degree - n + 1
                    # Reconstruct the symmetric child, with zero padding.
                    row = [0] * n + half + half[::-1][1 - old_degree % 2:] + [0] * n
                    start = n - parts[(i + 1) % 3]
                    pos = row[start : start + length]
                    neg = row[start - size : start - size + length]
                    delta = list(map(add, delta, map(sub, pos, neg)))
                if len(delta) != length or min(delta) < 0:
                    raise ArithmeticError((parts, "nonnegative difference check failed"))
                half = list(accumulate(delta))
                if 2 * sum(half) - (1 - degree % 2) * half[-1] != factorial(n):
                    raise ArithmeticError((parts, "order count failed"))
                layers[c][parts] = half
                cases += 1
                coeffs += length
        if c:
            del layers[c - 1]
    print("checked", cases, "nonempty triples and", coeffs, "differences")


if __name__ == "__main__":
    verify()
