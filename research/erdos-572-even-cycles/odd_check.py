"""Finite checks for the odd-field lift obstruction. Run with Python 3.10+."""

from random import Random


class Field:
    """Polynomial basis with a supplied monic modulus in ascending order."""

    def __init__(self, p, modulus):
        self.p = p
        self.m = m = len(modulus) - 1
        self.q = p**m
        self.F = F = range(self.q)
        assert modulus[-1] == 1
        digits = [[(x // p**i) % p for i in range(m)] for x in F]

        def encode(a):
            return sum((a[i] % p) * p**i for i in range(m))

        def product(x, y):
            a = [0] * (2 * m - 1)
            for i, u in enumerate(x):
                for j, v in enumerate(y):
                    a[i + j] += u * v
            for i in reversed(range(m, len(a))):
                for j, c in enumerate(modulus[:-1]):
                    a[i - m + j] -= a[i] * c
            return encode(a)

        self.add = [[encode([u + v for u, v in zip(x, y)]) for y in digits]
                    for x in digits]
        self.mul = [[product(x, y) for y in digits] for x in digits]
        assert all(set(row) == set(F) for row in self.mul[1:])
        self.inv = [None] + [row.index(1) for row in self.mul[1:]]
        self.neg = [row.index(0) for row in self.add]
        self.sub = [[row[self.neg[y]] for y in F] for row in self.add]

    def power(self, x, exponent):
        a = 1
        for _ in range(exponent):
            a = self.mul[a][x]
        return a

    def h3(self, values):
        """Multiply the reciprocal factors through degree three."""
        a, m = self.add, self.mul
        h1 = h2 = h3 = 0
        for x in values:
            h1 = a[h1][x]
            h2 = a[h2][m[x][h1]]
            h3 = a[h3][m[x][h2]]
        return h3

    def D(self, C, P):
        plus = self.h3(self.add[c][t] for c, t in zip(C, P))
        minus = self.h3(self.sub[c][t] for c, t in zip(C, P))
        return self.sub[self.mul[self.inv[2]][self.add[plus][minus]]][self.h3(C)]


def check_coefficients(f):
    """Interpolate r D(C;P) as a function on F^2, including the diagonal."""
    F, q = f.F, f.q
    add, sub, mul, inv = f.add, f.sub, f.mul, f.inv
    assert f.p == 3

    def weight(x, j):
        # Coefficient of X^j in the cardinal polynomial 1-(X-x)^(q-1).
        if j == 0:
            return int(x == 0)
        return f.neg[f.power(x, q - 1 - j)]

    for degree in range(3, q):
        b = [f.power(x, degree) for x in F]
        d = degree - 2
        i = d - int(d % 3 == 1)
        j = 2 * d + 1 - i
        u = [weight(x, i) for x in F]
        v = [weight(x, j) for x in F]
        coefficient = 0
        for y in F:
            for z in F:
                if y == z:
                    continue  # r D = 0
                r = sub[z][y]
                C, P = [], []
                for w in F:
                    if w in (y, z):
                        continue
                    t, s = inv[sub[y][w]], inv[sub[z][w]]
                    C.append(mul[f.neg[r]][sub[t][s]])
                    left, right = mul[t][sub[b[y]][b[w]]], mul[s][sub[b[z]][b[w]]]
                    P.append(mul[inv[f.neg[r]]][sub[left][right]])
                value = mul[r][f.D(C, P)]
                coefficient = add[coefficient][mul[value][mul[u[y]][v[z]]]]
        assert coefficient == (1 if d % 3 == 0 else 2), (q, degree, coefficient)
    print(f"q={q} recovered the predicted nonzero coefficient for {q-3} degrees")


def sample_cycle(f, rng):
    """Sample a normalized family, find a collision and check all incidences."""
    F, q = f.F, f.q
    add, sub, mul, inv = f.add, f.sub, f.mul, f.inv
    table = []
    for y in F:
        b = [rng.randrange(q) for _ in range(f.m)]
        row = []
        for x in F:
            value = mul[y][mul[x][x]]
            for j, c in enumerate(b):
                value = add[value][mul[c][f.power(x, f.p**j)]]
            row.append(value)
        table.append(row)

    def components(x, y):
        return mul[x][y], mul[x][mul[y][y]], table[y][x]

    def adjacent(v, t):
        # For either type, prescribe the first coordinate of the other type.
        kind, first, *tail = v
        x, y = (first, t) if kind == "P" else (t, first)
        return ("L" if kind == "P" else "P", t,
                *(sub[a][b] for a, b in zip(components(x, y), tail)))

    for y in F:
        start = ("L", y, 0, 0, 0)
        for z in F:
            if y == z:
                continue
            for lam in range(1, q):
                seen = {}
                for w in F:
                    if w in (y, z):
                        continue
                    path = [start]
                    for t in (mul[lam][inv[sub[y][w]]], w, mul[lam][inv[sub[z][w]]], z):
                        path.append(adjacent(path[-1], t))
                    end = path[-1]
                    if end in seen:
                        cycle = path + seen[end][-2:0:-1]
                        assert len(set(cycle)) == len(cycle) == 8
                        for a, b in zip(cycle, cycle[1:] + cycle[:1]):
                            point, line = (a, b) if a[0] == "P" else (b, a)
                            assert (point[0], line[0]) == ("P", "L")
                            assert tuple(add[i][j] for i, j in zip(point[2:], line[2:])) == (
                                components(point[1], line[1]))
                        return
                    seen[end] = path
    raise AssertionError("no collision")


def check_diagonal(f):
    """Evaluate h2 of the scaled point paths for all admissible h."""
    add, sub, mul = f.add, f.sub, f.mul
    squares = {mul[w][w] for w in f.F}
    count = 0
    for h in f.F:
        if f.neg[h] in squares:
            continue
        h1 = h2 = 0
        for w in range(1, f.q):
            t = mul[h][f.inv[add[mul[w][w]][h]]]
            square = mul[t][t]
            v = sub[mul[w][square]][mul[mul[h][f.inv[w]]][sub[1][square]]]
            h1 = add[h1][v]
            h2 = add[h2][mul[h1][v]]
        assert h1 == 0 and mul[16 % f.p][h2] == h
        count += 1
    assert count == (f.q - 1) // 2
    print(f"q={f.q} verified h2(V)=h/16 for {count} directions")


def main():
    rng = Random(572)
    for p, modulus in [(3, [1, 0, 1]), (3, [1, -1, 0, 1]),
                       (5, [0, 1]), (7, [0, 1]), (5, [2, 0, 1])]:
        f = Field(p, modulus)
        assert f.h3(f.inv[f.mul[x][f.sub[1][x]]] for x in range(2, f.q)) == p - 2
        if p == 3:
            check_coefficients(f)
        else:
            check_diagonal(f)
        for _ in range(32):
            sample_cycle(f, rng)
        print(f"q={f.q} verified h3(C) and 32 simple eight-cycles")


if __name__ == "__main__":
    main()
