"""Finite part of the one-vertex theorem. Python 3.10+, integer arithmetic only."""

from itertools import accumulate
from math import comb, factorial


def require(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def small():
    # The coefficient bound is 17!, so evaluation at q packs without carries.
    q = 1 << 56
    require(factorial(17) < q)
    previous = [1]
    normal = 1
    count = 1
    for s in range(1, 17):
        normal *= (q**s - 1) // (q - 1)
        current = []
        for mask in range(1 << s):
            value = normal << (56 * mask.bit_count())
            for i in range(s):
                sub = (mask & ((1 << i) - 1)) | ((mask >> (i + 1)) << i)
                degree = i + 1 - ((mask >> i) & 1)
                value += previous[sub] << (56 * degree)
            current.append(value)
            last = 0
            for j in range(s * (s + 1) // 4 + 1):
                digit = value & (q - 1)
                require(last <= digit, s, mask, j)
                last = digit
                value >>= 56
            count += 1
        previous = current
    return count


def diff(p):
    return [a - b for a, b in zip(p + [0], [0] + p)]


def split(p, k, r):
    # Divide [k]![r]! by [r] and multiply by [k+1].
    degree = len(p) - 1 + k + 1 - r
    out = []
    for i in range(degree + 1):
        v = p[i]
        if i > k:
            v -= p[i - k - 1]
        if i >= r:
            v += out[i - r]
        out.append(v)
    return out


def shifts(s, k, u):
    e = (s * (u + k) - 2 * k * u + s // 2) // s
    cost = sum(
        comb(u, a) * comb(s - u, k - a) * abs(u + k - 2 * a - e)
        for a in range(min(k, u) + 1)
    )
    return e, cost


def middle():
    normal = [1]
    count = 0
    for s in range(1, 128):
        normal = list(accumulate(a - b for a, b in
                                 zip(normal + [0] * s, [0] * s + normal)))[:-1]
        if s < 17:
            continue
        D = s * (s + 1) // 2
        bonds = range((D - s + 1) // 2 + 1, D // 2 + 1)
        m = diff(normal)
        half = s // 2
        rows = [[0] * (half + 1) for _ in bonds]
        p = normal
        for k in range(half + 1):
            r = s - k
            require(sum(p) == factorial(k) * factorial(r), s, k)
            g = diff(p)
            radius = max(map(abs, diff(diff(g))))
            data = [shifts(s, k, u) for u in range(half + 1)]
            for j, row in zip(bonds, rows):
                d = D - 2 * j + 1
                if s <= 20:
                    h = [a - b for a, b in zip([0] * d + g, g + [0] * d)]
                    lip = max(map(abs, diff(h)))
                else:
                    lip = d * radius
                for u, (e, cost) in enumerate(data):
                    require(0 <= j - e < j + d - e < len(m), s, k, j, u)
                    row[u] += (1 + (k != r)) * (m[j - e] - m[j + d - e] - lip * cost)
            if k < half:
                p = split(p, k, r)
        for j, row in zip(bonds, rows):
            for u, bound in enumerate(row):
                require(bound > 0, s, j, u, bound)
                count += 1
    return count


if __name__ == "__main__":
    print("Small oriented profiles:", small(), flush=True)
    print("Central lower bounds:", middle())

