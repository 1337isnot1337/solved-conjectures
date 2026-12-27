"""Finite checks of the cubic trace identity and the nonsubfield transfer."""

from itertools import combinations, product


class Field:
    """Power-basis vectors, low coefficient first. Include the monic term."""

    def __init__(self, prime, modulus):
        self.p, self.modulus = prime, modulus
        self.n = n = len(modulus) - 1
        self.basis = [tuple(int(i == j) for i in range(n)) for j in range(n)]
        self.zero = (0,) * n
        self.one, self.x = self.basis[:2]

    def sub(self, a, b):
        return tuple((u - v) % self.p for u, v in zip(a, b))

    def mul(self, a, b):
        n = self.n
        terms = [0] * (2 * n - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                terms[i + j] += x * y
        for k in range(2 * n - 2, n - 1, -1):
            for j, coeff in enumerate(self.modulus[:-1]):
                terms[k - n + j] -= coeff * terms[k]
        return tuple(a % self.p for a in terms[:n])

    def power(self, a, n):
        result = self.one
        for _ in range(n):
            result = self.mul(result, a)
        return result

    def trace(self, a):
        return sum(self.mul(a, e)[i] for i, e in enumerate(self.basis)) % self.p


def check_cube(p, modulus):
    # A cubic with no root is irreducible.
    assert all(sum(c * i**j for j, c in enumerate(modulus)) % p
               for i in range(p))
    field = Field(p, modulus)
    elements = list(product(range(p), repeat=3))
    traces = {a: field.trace(a) for a in elements}
    assert all(list(traces.values()).count(t) == p**2 for t in range(p))
    second = {a: field.sub(field.zero, field.power(a, p+p*p)) for a in elements}
    norms = {a: field.power(a, 1+p+p*p) for a in elements}
    assert all(v[1:] == (0, 0) for v in norms.values())
    for a, b in combinations(elements, 2):
        det = field.sub(field.mul(a, second[b]), field.mul(b, second[a]))
        value = (norms[b][0] - norms[a][0] + traces[det]) % p
        assert value == norms[field.sub(b, a)][0] != 0
    print(f"q={p**3}: {len(elements)} parameters, {p**2} points per parameter")


def representative(field, targets):
    """Recover an element from its trace pairings with the power basis."""
    basis, p = field.basis, field.p
    rows = [[field.trace(field.mul(a, b)) for b in basis] + [target]
            for a, target in zip(basis, targets, strict=True)]
    for j in range(field.n):
        i = next(i for i in range(j, field.n) if rows[i][j])
        rows[j], rows[i] = rows[i], rows[j]
        inverse = pow(rows[j][j], -1, p)
        rows[j] = [t * inverse % p for t in rows[j]]
        for i, row in enumerate(rows):
            if i != j:
                rows[i] = [(x - row[j] * y) % p
                           for x, y in zip(row, rows[j])]
    return tuple(row[-1] for row in rows)


def check_transfer():
    # k = F_9, K = F_(3^9). Neither contains the other.
    k = Field(3, (1, 0, 1))
    big = Field(3, (-1, -1, 1, 0, 1, 0, 1, 0, 0, 1))
    # If t^3-t=1 and x^3-x=t^2 then x generates K.
    # t^2(t^2-1)^2=1 and Tr_(27/3)(t^2)=2.
    assert all((i*i+1) % 3 for i in range(3))
    assert big.power(big.x, 27) != big.x
    z = big.x
    for _ in range(9):
        z = big.power(z, 3)
    assert z == big.x
    m, w = 3, 3
    vectors = list(product(range(m), range(k.n)))
    xs = [big.basis[i*w+j] for i, j in vectors]
    ys = []
    for i, j in vectors:
        targets = [k.trace(k.mul(k.power(k.x, b), k.basis[j])) if a == i else 0
                   for a, b in product(range(m), range(w))]
        ys.append(representative(big, targets))
    for (i, j), x in zip(vectors, xs):
        for (a, b), y in zip(vectors, ys):
            u = big.mul(x, y)
            result = representative(k, [big.trace(big.mul(e, u))
                                        for e in big.basis[:k.n]])
            assert result == (k.mul(k.basis[j], k.basis[b]) if i == a else k.zero)
    print("p=3, h=9, d=2, m=3: all 36 basis products matched")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_cube(3, (-1, -1, 0, 1))
    check_cube(5, (1, 1, 0, 1))
    check_transfer()
