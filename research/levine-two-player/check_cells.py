"""Small exact checks for the two-cell reduction. Standard library only."""
from fractions import Fraction as Q
from itertools import product
from math import factorial
from random import Random


def require(test, witness):
    if not test:
        raise ArithmeticError(witness)


def cube(m):
    return tuple(product((-1, 1), repeat=m))


def cells(r):
    parts = [[] for _ in range(4)]
    for y in cube(r):
        mixed = [i for i in range(3) if y[i] == 1 and y[(i + 1) % 3] == -1]
        parts[mixed[0] if mixed else 3].append(y)
    return parts


def check(parts, m, table):
    # Indices start at zero. An unused final position has coefficient zero.
    a, b, c, mono = parts
    n = len(c)
    r = len(c[0])
    outputs = [(y, 0) for y in a] + [(y, 1) for y in b]
    outputs += list(zip(c + mono, table, strict=True))
    coeff = [[sum(y[j] for y, i in outputs if i == label) for j in range(r)]
             for label in range(m)]
    direct = sum(max(0, *(sum(x[i] * coeff[i][j] for i in range(m))
                          for j in range(r))) for x in cube(m))
    phi = eta = cont = 0
    xs = cube(m - 2)
    for x in xs:
        left = [x[i - 2] for i in table[:n]]
        right = [x[i - 2] for i in table[n:]]
        d = abs(sum(left))
        # Append a fresh independent sign by using zero conditional means.
        h = [sum(v * y[j] for v, y in zip(left, c)) for j in range(3, r)] + [0]
        t = sum(v * y[0] for v, y in zip(right, mono))
        k = [sum(v * y[j] for v, y in zip(right, mono)) - t
             for j in range(3, r)] + [-t]
        w = max(u + v for u, v in zip(h, k))
        cont += max(0, *k)
        eta += min(d, n - d)
        phi += d + 2 * max(0, w - n - d) + max(0, w - n + d)
    den = n * len(xs)
    require(direct == 5 * den + phi, ("identity", table))
    require(phi <= den + cont - eta, ("loss", table))
    if len(set(table[:n])) == 1:
        require(phi == den + cont, ("sharpness", table))
    if len(set(table[:n])) == 2 and table[:n].count(table[0]) == n // 2:
        require(8 * phi <= 11 * den, ("balanced split", table))


def main():
    small = cells(4)
    count = 0
    for table in product((2, 3), repeat=8):
        check(small, 4, table)
        count += 1
    random = Random(1764)
    for m, r in [(5, 4), (6, 5), (7, 6)]:
        parts = cells(r)
        n = len(parts[-1])
        for rep in range(48):
            table = [random.randrange(2, m) for _ in range(2 * n)]
            if rep % 3 == 0:
                table[:n] = [2, 3] * (n // 2)
                left = table[:n]
                random.shuffle(left)
                table[:n] = left
            if rep % 3 == 1:
                table[:n] = [2] * n
            check(parts, m, table)
            count += 1

    # Check piecewise linear bound at endpoints and both interior knots.
    for beta in (-1, 0, Q(4, 5), 1):
        upper = (1 + min(Q(2, 5), Q(6, 5) - beta)) / 2
        upper += Q(3, 8) * (1 + max(0, beta))
        require(upper <= Q(11, 8), ("chord", beta))
    e = Q(1, 1920)
    require(Q(7, 5) - 32 * e == Q(11, 8) + 16 * e, "radius")
    require(Q(2, 5) - (5 + Q(11, 8)) / 16 == Q(1, 640), "gap")
    require(sum(Q(41, 10) ** j / factorial(j) for j in range(16)) > 60, "log")
    require(Q(1, 60) < Q(13, 100) ** 2, "variance")
    require(Q(41, 300) < Q(37, 100) ** 2, "moment")
    require(Q(137, 100) < Q(7, 5) - 32 * e, "diffuse")
    print(f"Passed {count} selector tables and rational bounds.")


if __name__ == "__main__":
    main()
