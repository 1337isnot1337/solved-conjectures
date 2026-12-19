"""Small tests for the coefficient arrays in the affine box obstruction."""

from itertools import combinations, product


def require(value, label):
    if not value:
        raise RuntimeError(label)


def positions(rows, labels, table):
    moves = {}
    for s in labels:
        moves[s] = {}
    for r in rows:
        require(set(table[r].values()) == set(labels), "row is not bijective")
        for c, s in table[r].items():
            moves[s][r] = c
    for cols in moves.values():
        require(set(cols.values()) == set(rows), "symbol does not cover columns")
    return moves


def mul(a, b):
    # GF(8) with modulus x^3 + x + 1, represented in a polynomial basis.
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 11
    return out


def trace(a):
    b = mul(a, a)
    t = a ^ b ^ mul(b, b)
    require(t in (0, 1), "trace outside GF(2)")
    return t


def even_construction():
    rows = range(8)
    a = {r: {c: mul(mul(r ^ c, r ^ c), r ^ c) for c in rows} for r in rows}
    moves = positions(rows, rows, a)
    for p, q, r in product(rows, repeat=3):
        require(moves[p][moves[q][moves[p][r]]] == moves[q][r], "even reflection")
    # For each first vertex layer w, tabulate A(w) - E from Construction 3.1.
    values = {}
    for w, r, c in product(rows, repeat=3):
        square = mul(r, r)
        values[w, r, c] = trace(mul(w ^ mul(square, square), a[r][c]))
    counts = {}
    pairs = list(combinations(rows, 2))
    for (r, s), (c, d) in product(pairs, repeat=2):
        # Enumerate the actual scalar lifts. If two w work on the same four
        # lifted vertices, the resulting triples would form a box.
        total = 0
        for i, j, k, l in product(range(2), repeat=4):
            eligible = 0
            for w in rows:
                first = values[w, r, c] ^ i ^ k
                if first == values[w, s, c] ^ j ^ k == values[w, r, d] ^ i ^ l == values[w, s, d] ^ j ^ l:
                    eligible += 1
            require(eligible <= 1, "box over GF(8)")
            total += eligible
        # Each signature occurs twice, by simultaneous complementation.
        counts[total // 2] = counts.get(total // 2, 0) + 1
    print("Lifted GF(8) rectangles by number of compatible signatures:", counts)


def classifications_over_two():
    """Compare the line test to the proposed list of quadratic maps."""
    from itertools import permutations

    vec = range(8)

    def linear(cols, x):
        v = 0
        for i in range(3):
            if x & (1 << i):
                v ^= cols[i]
        return v

    def quad(x):
        a, b, c = x & 1, (x >> 1) & 1, x >> 2
        return (b * c) + 2 * (a * c) + 4 * (a * b)

    matrices = list(product(vec, repeat=3))
    automorphisms = [tuple(linear(m, x) for x in vec) for m in matrices
                     if len({linear(m, x) for x in vec}) == 8]
    forms = set()
    generated = set()
    for m in matrices:
        f = tuple(quad(x) ^ linear(m, x) for x in vec)
        if len(set(f)) != 8:
            continue
        forms.add(f)
        for t in automorphisms:
            generated.add(tuple(t[y] for y in f))
        # Replay the proposed scalar correction on every label rectangle.
        inv = {v: x for x, v in enumerate(f)}
        for r, s in combinations(vec, 2):
            for c, d in combinations(vec, 2):
                x, y, z, t = inv[r ^ c], inv[s ^ c], inv[r ^ d], inv[s ^ d]
                mix = x ^ y ^ z ^ t
                if mix:
                    require(len({x, y, z, t}) == 4, "plane with nonzero mixed difference")
                else:
                    correction = (r & (x ^ z)).bit_count() + (s & (y ^ t)).bit_count()
                    require(correction % 2, "offset failed")
    fibers = set()
    for tail in permutations(range(1, 8)):
        f = (0,) + tail
        if all(len({f[x] ^ f[x ^ a] for x in vec}) == 4 for a in range(1, 8)):
            fibers.add(f)
    require(forms and fibers == generated, "normal forms and line tests disagree")
    print(f"Over GF(2): {len(forms)} normalized forms and {len(generated)} permutations after linear output changes.")


def odd_example():
    # A noncommutative group of order 27. The symbol moves obey the
    # reflection law, though the repeated row differences rule out a lift.
    v = list(product(range(3), repeat=3))

    def act(u, x):
        i, j, h = u
        a, b, c = x
        return ((a + i) % 3, (b + j) % 3, (c + h + i * b - j * a) % 3)

    table = {r: {act(u, r): u for u in v} for r in v}
    moves = positions(v, v, table)
    inv = {u: {s: r for r, s in move.items()} for u, move in moves.items()}
    count = 0
    for a, b in product(v, repeat=2):
        reflected = tuple((2 * i - j) % 3 for i, j in zip(a, b))
        for r in v:
            require(moves[a][inv[b][moves[a][r]]] == moves[reflected][r], "odd reflection")
            count += 1
    commute = {b: {a for a in v if all(act(a, act(b, r)) == act(b, act(a, r)) for r in v)}
               for b in v}
    require(any(len(k) < len(v) for k in commute.values()), "all moves commute")
    r = (0, 0, 0)
    for b in v[1:]:
        s = act(b, r)
        columns = {act(a, r) for a in commute[b]}
        require(len(columns) > 3, "too few equal differences")
        for c in columns:
            diff = tuple((i - j) % 3 for i, j in zip(table[r][c], table[s][c]))
            require(diff == b, "wrong difference")
    print(f"Odd example: {count} reflection checks, nonzero centralizer sizes",
          sorted({len(commute[b]) for b in v[1:]}))


if __name__ == "__main__":
    even_construction()
    odd_example()
    classifications_over_two()
