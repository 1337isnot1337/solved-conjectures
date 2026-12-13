"""Finite checks for RIGIDITY.md and EXTENSIONS.md, standard Python 3."""

from fractions import Fraction
from itertools import combinations, product


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def check_linear(rows, q, *, simple):
    for i, row in enumerate(rows):
        assert row.bit_count() == q and row.bit_length() <= len(rows)
        if simple:
            assert not (row >> i) & 1
        assert all((rows[j] >> i) & 1 for j in bits(row))
        for j in range(i):
            assert (row & rows[j]).bit_count() <= 1


def check_groups(rows, q, g, *, simple):
    """Obtain the leave, its groups and the length-three counts directly."""
    check_linear(rows, q, simple=simple)
    n = len(rows)
    assert n == q * (q - 1) + g
    group = []
    for i, row in enumerate(rows):
        through = 0
        for j in bits(row):
            through |= rows[j]
        group.append(((1 << n) - 1) ^ through | (1 << i))
    for i, cell in enumerate(group):
        assert cell.bit_count() == g
        assert all(group[j] == cell for j in bits(cell))
        # Every common neighbour contributes one to the two-step count
        # except at the start itself. Check all off-incidence walk counts.
        two_steps = sum(1 << j for j, r in enumerate(rows)
                        if j != i and r & rows[i])
        for j, r in enumerate(rows):
            if not (r >> i) & 1:
                assert (r & two_steps).bit_count() >= q - 1
    return sorted(set(group))


def binary_product(a, b, q):
    modulus = {4: 0b111, 8: 0b1011, 16: 0b10011}[q]
    ans = 0
    while b:
        if b & 1:
            ans ^= a
        a <<= 1
        if a & q:
            a ^= modulus
        b >>= 1
    return ans


def det_graph(q):
    points = list(product(range(q), repeat=2))[1:]
    mul = [[binary_product(x, y, q) for y in range(q)] for x in range(q)]
    return [sum(1 << i for i, (a, b) in enumerate(points)
                if mul[x][b] ^ mul[y][a] == 1) for x, y in points]


def extend(rows, groups):
    out = rows.copy()
    for i in range(0, len(groups), 2):
        x, y = groups[i:i + 2]
        a = len(out)
        for u in bits(x):
            out[u] = out[u] & ~y | (1 << a)
        for v in bits(y):
            out[v] = out[v] & ~x | (1 << (a + 1))
        out.extend([x | (1 << (a + 1)), y | (1 << a)])
    return out


def matchings(vertices, rows):
    """Every matching, not necessarily perfect, inside the vertex mask."""
    if not vertices:
        yield ()
        return
    v = next(bits(vertices))
    rest = vertices ^ (1 << v)
    yield from matchings(rest, rows)
    for w in bits(rest & rows[v]):
        for tail in matchings(rest ^ (1 << w), rows):
            yield ((v, w),) + tail


def one_new_vertex(rows, q):
    # No new old-old edges. Every lost edge must be in a matching on
    # the old neighbourhood of the new vertex, by minimum degree.
    tried = survived = 0
    for degree in (q, q + 1):
        for choice in combinations(range(len(rows)), degree):
            new = sum(1 << x for x in choice)
            for matching in matchings(new, rows):
                check = rows.copy()
                for v, w in matching:
                    check[v] ^= 1 << w
                    check[w] ^= 1 << v
                tried += 1
                # A new four-cycle exists exactly when an old vertex
                # retains two neighbours in the chosen set.
                survived += all((r & new).bit_count() < 2 for r in check)
    return tried, survived


def baer(r):
    # a + b*r codes a + b*u in F_(r^2), u^2 a nonsquare in F_r.
    q = r * r
    d = next(v for v in range(2, r) if pow(v, (r - 1) // 2, r) == r - 1)

    def mult(x, y):
        a, b = x % r, x // r
        c, e = y % r, y // r
        return (a * c + d * b * e) % r + r * ((a * e + b * c) % r)

    mul = [[mult(x, y) for y in range(q)] for x in range(q)]
    points = [(1, a, b) for a, b in product(range(q), repeat=2)]
    points += [(0, 1, a) for a in range(q)] + [(0, 0, 1)]
    points = [x for x in points if max(x) >= r]

    def incident(x, y, z, a, b, c):
        w, u, v = mul[x][c], mul[y][b], mul[z][a]
        return ((w + v - 2 * u) % r == 0
                and (w // r + v // r - 2 * (u // r)) % r == 0)

    rows = [sum(1 << j for j, w in enumerate(points) if incident(*p, *w))
            for p in points]
    groups = check_groups(rows, q, q - r, simple=False)
    loops = sum(1 << i for i, row in enumerate(rows) if row >> i & 1)
    assert loops.bit_count() == q - r
    assert all((cell & loops).bit_count() in (0, 2) for cell in groups)
    print(f"Baer q={q}: {len(rows)} rows, {len(groups)} groups, "
          f"{sum(bool(x & loops) for x in groups)} groups with loops")


def check_constants():
    # Coefficients after dividing the bounds in the proof by eta
    # and using 0 < eta <= 1. Here H/q <= 9*10^(-6)*eta^2.
    u = Fraction(1, 10**6)
    assert 20 * u < Fraction(3, 4)
    assert 9 * u + 4 * Fraction(3, 1000) + 4 * u < Fraction(1, 80)
    assert 2 * (Fraction(1, 8) - Fraction(1, 20)) > 9 * u
    assert u / 8 == Fraction(1, 8000000)


if __name__ == "__main__":
    check_constants()
    for order in (4, 8, 16):
        source = det_graph(order)
        classes = check_groups(source, order, order - 1, simple=True)
        for t in range(0, order + 1, 2):
            graph = extend(source, classes[:t])
            check_linear(graph, order, simple=True)
            assert sum((x & ~y).bit_count() for x, y in zip(source, graph)) == t * (order - 1)
        print(f"Binary q={order}: {len(classes)} groups, {order // 2 + 1} extensions")
        if order == 4:
            attempts, good = one_new_vertex(source, order)
            print(f"q=4 star and matching choices: {attempts}, survivors: {good}")
            assert good == 0
    for prime in (3, 5):
        baer(prime)
