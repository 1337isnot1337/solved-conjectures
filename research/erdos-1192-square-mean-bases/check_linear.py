"""Exact examples and checks for LINEAR.md. Run with Python 3, no dependencies."""

from collections import Counter
from itertools import product


def need(ok):
    if not ok:
        raise ArithmeticError("check failed")


def split_example(q):
    """Three projective lines in a split torus with almost full mixed coverage."""
    f = range(1, q)
    a = [(x, 1, 1) for x in f]
    b = [(pow(y, -1, q), pow(y, -1, q), pow(y - 1, -1, q)) for y in range(2, q)]
    c = [(1, z, z - 1) for z in range(2, q)]

    def counts(left, middle, right):
        return Counter(tuple(u * v * w % q for u, v, w in zip(x, y, z))
                       for x, y, z in product(left, middle, right))

    mixed = counts(a, b, c)
    need(len(mixed) == (q - 1) * (1 + (q - 2) * (q - 3)))
    need(all(n == (q - 2 if y == z == 1 else 1)
             for (_, y, z), n in mixed.items()))
    e = counts(a, a, a)
    need(sum(n * n for n in e.values()) == (q - 1) ** 5)
    for line in (b, c):
        need(len(counts(line, line, line)) <= (q - 1) ** 2)


def projective_pair(q):
    """The order-two comparison over F_q[t]/(t^3 + a t + b), for prime q."""
    a, b = next((a, b) for a, b in product(range(q), repeat=2)
                if all((z ** 3 + a * z + b) % q for z in range(q)))

    def point(x):
        pivot = next(t for t in x if t)
        return tuple(t * pow(pivot, -1, q) % q for t in x)

    def mul(x, y):
        coeff = [0] * 5
        for i, u in enumerate(x):
            for j, v in enumerate(y):
                coeff[i + j] += u * v
        for j in (4, 3):
            coeff[j - 3] -= b * coeff[j]
            coeff[j - 2] -= a * coeff[j]
        return point([z % q for z in coeff[:3]])

    group = {point(x) for x in product(range(q), repeat=3) if any(x)}
    line = [x for x in group if x[2] == 0]
    need(len(group) == q * q + q + 1 and len(line) == q + 1)
    need(all(any(mul(g, x) in line for x in line) for g in group))
    counts = Counter(mul(x, y) for x, y in product(line, repeat=2))
    need(sum(n * n for n in counts.values()) == 2 * len(line) ** 2 - len(line))


def nilpotent():
    """Enumerate subspaces of the three copies of (t) in F_2[t]/(t^3)."""
    # Bits 0, 1, 2 are the three t coefficients. Bits 3, 4, 5 encode t^2.
    subspaces = {frozenset([0])}
    frontier = list(subspaces)
    while frontier:
        u = frontier.pop()
        for v in range(1, 64):
            if v in u:
                continue
            new = u.union(x ^ v for x in u)
            if new not in subspaces:
                subspaces.add(new)
                frontier.append(new)
    need(len(subspaces) == 2825)
    onto = closed = 0
    for u in subspaces:
        if not all(len({x & ~(9 << i) for x in u}) == 16 for i in range(3)):
            continue
        onto += 1
        if not all(((x & y & 7) << 3) in u for x, y in product(u, repeat=2)):
            continue
        closed += 1
        need(set(range(0, 64, 8)).issubset(u))
        need(len(u) == 64 or all((x & 7).bit_count() % 2 == 0 for x in u))
    need(closed == 2)
    return len(subspaces), onto, closed


def weights():
    """Test the cell inequality by total weighted incidence per color."""
    checked = 0
    for r in range(3, 9):
        for counts in product(range(5), repeat=r):
            h = sum(counts)
            if h == 0:
                continue
            colors = sum(z > 0 for z in counts)
            cost = sum(max(0, h - z - 1) for z in counts)
            need(cost == (r - 1) * h - r + int(colors == 1))
            active = h * (int(h >= 2) + int(colors == r))
            need(2 * cost >= (r - 2) * active)
            checked += 1
    return checked


if __name__ == "__main__":
    for prime in (5, 7, 11, 13, 17, 19, 23, 29, 31):
        split_example(prime)
    for prime in (2, 3, 5, 7, 11):
        projective_pair(prime)
    print("9 order-three examples and 5 order-two examples passed")
    print("Nilpotent subspaces, onto every pair, also closed under products", nilpotent())
    print("Weighted cell comparisons", weights())
