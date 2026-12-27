"""Direct counts for small-cover congruences. Python 3.11+, standard library."""
from collections import Counter
from itertools import combinations, product
from random import Random


def latin_counts(square):
    """Group sets by the repeated row, then by used columns and symbols."""
    n = len(square)
    assert all(set(row) == set(range(n)) for row in (*square, *zip(*square)))
    entries = [[(1 << c, 1 << z) for c, z in enumerate(row)] for row in square]
    full = (1 << n) - 1
    t = q = qmin = 0
    for r, repeated in enumerate(entries):
        counts = {(0, 0): 1}
        for i, row in enumerate(entries):
            if i == r:
                continue
            nxt = Counter()
            for (cols, syms), weight in counts.items():
                for c, z in row:
                    nxt[cols | c, syms | z] += weight
            counts = nxt
        for (cols, syms), weight in counts.items():
            if cols.bit_count() < n - 2 or syms.bit_count() < n - 2:
                continue
            if r == 0:
                for c, z in repeated:
                    if cols | c == full and syms | z == full:
                        t += weight
            for (a, x), (b, y) in combinations(repeated, 2):
                if cols | a | b != full or syms | x | y != full:
                    continue
                q += weight
                # All other rows have a private row label. Each of these
                # two entries must have a private column or a private symbol.
                if not ((cols & a and syms & x) or (cols & b and syms & y)):
                    qmin += weight
    return t, q, qmin


def transversal_count(square):
    """Find examples in both residue classes using row-by-row search."""
    n = len(square)

    def visit(r, cols, syms):
        if r == n:
            return 1
        return sum(visit(r + 1, cols | (1 << c), syms | (1 << z))
                   for c, z in enumerate(square[r])
                   if not (cols >> c & 1 or syms >> z & 1))

    return visit(0, 0, 0)


def random_square(n, rng):
    unused = [set(range(n)) for _ in range(n)]
    square = []
    for _ in range(n):
        row = []

        def fill():
            if len(row) == n:
                return True
            options = sorted(unused[len(row)].difference(row))
            rng.shuffle(options)
            for z in options:
                row.append(z)
                if fill():
                    return True
                row.pop()
            return False

        assert fill()
        for c, z in enumerate(row):
            unused[c].remove(z)
        square.append(row)
    return square


def direct_counts(edges, n, d):
    """Enumerate subsets by positions in the list, preserving multiplicities."""
    masks = [sum(1 << (i*n + a) for i, a in enumerate(e)) for e in edges]
    full = (1 << (n*d)) - 1
    t = q = qmin = 0
    for group in combinations(masks, n):
        used = 0
        for mask in group:
            used |= mask
        if used == full:
            t += 1
    for group in combinations(masks, n+1):
        used = shared = 0
        for mask in group:
            shared |= used & mask
            used |= mask
        if used == full:
            q += 1
            if all(mask & ~shared for mask in group):
                qmin += 1
    return t, q, qmin


def verify(counts, simple=True):
    t, q, qmin = counts
    assert (t - 2*q) % 4 == 0, counts
    if simple:
        assert (q - qmin) % 2 == 0, counts


def run_squares(rng):
    samples = [[[(r+c) % n for c in range(n)] for r in range(n)] for n in (2, 4, 6)]
    samples.append([[r ^ c for c in range(4)] for r in range(4)])
    samples.extend(random_square(6, rng) for _ in range(4))
    for _ in range(200):
        square = random_square(8, rng)
        if transversal_count(square) % 4 == 2:
            samples.append(square)
            break
    else:
        raise AssertionError("No order-eight example with residue two")
    for square in samples:
        n = len(square)
        result = latin_counts(square)
        t, q, qmin = result
        assert t == transversal_count(square) and q - qmin == n*(n-1)*t
        if n <= 4:
            edges = [(i, j, z) for i, row in enumerate(square) for j, z in enumerate(row)]
            assert result == direct_counts(edges, n, 3)
        verify(result)
        print("order", n, "counts", result)
        if n == 8:
            print("rows", [''.join(map(str, row)) for row in square])


def run_arrays(rng):
    # At order two adjacent tuples differ in one coordinate. Test every
    # choice of multiplicities 0,1,2 with constant line parity in dimension 3.
    tuples = list(product(range(2), repeat=3))
    cases = Counter()
    for mult in product(range(3), repeat=len(tuples)):
        parities = {(mult[i] + mult[i ^ j]) % 2 for i in range(8) for j in (1, 2, 4)}
        if len(parities) != 1:
            continue
        edges = [v for v, k in zip(tuples, mult) for _ in range(k)]
        simple = max(mult) <= 1
        verify(direct_counts(edges, 2, 3), simple)
        cases[parities.pop(), simple] += 1
    print("order-two tensors by (line parity, simple)", sorted(cases.items()))

    # A binary box changes every line count by an even amount. Start from
    # either the empty array or the addition table. Toggle two boxes at order
    # four and one at order two, where the box is the whole array.
    for n, d in ((4, 3), (2, 4), (2, 5)):
        for odd in (0, 1):
            for _ in range(6):
                edges = {v for v in product(range(n), repeat=d) if odd and sum(v) % n == 0}
                for _ in range(2 if n == 4 else 1):
                    box = [rng.sample(range(n), 2) for _ in range(d)]
                    edges.symmetric_difference_update(product(*box))
                for axis in range(d):
                    counts = Counter(e[:axis] + e[axis+1:] for e in edges)
                    assert all(counts[k] % 2 == odd for k in product(range(n), repeat=d-1))
                verify(direct_counts(sorted(edges), n, d))
    print("36 box tests passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    rng = Random(171202460)
    run_squares(rng)
    run_arrays(rng)
