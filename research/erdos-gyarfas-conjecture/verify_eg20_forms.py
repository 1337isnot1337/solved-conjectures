"""Exact binary checks of TRIPOD-FORMS-EG20.md. Run with Python 3.12+."""

from random import Random

from verify_eg20_detours import partitions


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def bit(mask, i):
    return (mask >> i) & 1


def dot(a, b):
    return (a & b).bit_count() % 2


class StarGraph:
    """Edge order consists of the circle edges followed by the spokes."""

    def __init__(self, triples):
        n = self.n = 3 * len(triples)
        self.circle = (1 << n) - 1
        self.triples = triples
        self.orders = [[(i - 1) % n, i, i + n] for i in range(n)]
        self.orders += [[n + x for x in a] for a in triples]
        self.free = [n + i for a in triples for i in a[:2]]
        self.basis = [self.integrate((1 << a[j]) | (1 << a[2]))
                      for a in triples for j in (0, 1)]

    def integrate(self, spokes):
        assert spokes.bit_count() % 2 == 0
        mask = spokes << self.n
        b = 0
        for i in range(self.n):
            b ^= bit(spokes, i)
            mask |= b << i
        return mask

    def tau(self, x, twists):
        value = x & ~twists
        for a, b, c in self.orders:
            value ^= (bit(x, b) << a) | (bit(x, c) << b) | (bit(x, a) << c)
        return value

    def rows(self, red, twists):
        change = self.tau(red, twists)
        rows = []
        for u in self.basis:
            row = self.tau(u, twists) ^ (change & u)
            rows.append(sum(dot(row, v) << j for j, v in enumerate(self.basis)))
        return rows

    def components(self, red):
        links = {}
        for incident in self.orders:
            active = [e for e in incident if bit(red, e)]
            assert len(active) in (0, 2)
            if active:
                a, b = active
                links.setdefault(a, []).append(b)
                links.setdefault(b, []).append(a)
        while links:
            front = [next(iter(links))]
            mask = 0
            while front:
                e = front.pop()
                if e in links:
                    mask |= 1 << e
                    front.extend(links.pop(e))
            yield mask


def test_small(rng):
    red_count = kernel_count = full_count = 0
    for t in (1, 2, 3):
        for triples in partitions(tuple(range(3 * t))):
            g = StarGraph(triples)
            a = rng.getrandbits(2 * g.n)
            u = g.basis
            assert rank(u) == 2 * t
            for x in u + [g.circle]:
                assert dot(g.tau(x, a), x) == dot(a, x)
                for y in u:
                    assert dot(g.tau(x, a), y) == dot(g.tau(y, a), x)
            choices = [0]
            for x in u:
                choices.extend([z ^ x for z in choices])
            for z in choices:
                red = g.circle ^ z
                parts = list(g.components(red))
                change = g.tau(red, a)
                for p in parts:
                    w = g.tau(p, a) ^ (p & change)
                    assert not any(dot(w, v) for v in u + [g.circle])
                    kernel_count += 1
                full = rank(g.rows(red, a)) == 2 * t
                assert not full or len(parts) == 1
                full_count += full
                red_count += 1
    print(f"{red_count} choices, {kernel_count} components, {full_count} nonsingular")


def test_completion(rng, r):
    # Three blocks. Active labels 0,...,r-1 occur between inactive labels.
    # After removing them, the inactive pairs have all consecutive shifts.
    word = []
    for shift in range(3):
        for i in range(r):
            word.extend((2 * r + (i + shift) % r, i, r + (i + 1) % r))
    triples = [tuple(i for i, x in enumerate(word) if x == j) for j in range(3 * r)]
    g = StarGraph(triples)
    a = rng.getrandbits(2 * g.n)
    forced = sum(1 << (j * 3 * r - 1) for j in range(1, 4))
    cycles = []
    for i in range(0, r - 1, 2):
        y = g.basis[2 * i] ^ g.basis[2 * i + 1]
        y ^= g.basis[2 * (i + 1)] ^ g.basis[2 * (i + 1) + 1]
        assert len(list(g.components(y))) == 1 and not y & forced
        assert not any(y & z for z in cycles)
        cycles.append(y)
        a ^= y & g.tau(y, a)
    assert rank(cycles) == r // 2
    size = len(g.basis)
    rows = g.rows(g.circle, a)
    assert rank([w >> (2 * r) for w in rows[:2 * r]]) == 2 * r
    # Toggle an unrestricted diagonal entry whenever it removes a kernel direction.
    for i in range(2 * r, size):
        before = rank(rows)
        rows[i] ^= 1 << i
        if rank(rows) > before:
            a ^= 1 << g.free[i]
        else:
            rows[i] ^= 1 << i
    assert rows == g.rows(g.circle, a)
    assert rank(rows) == size
    for y in cycles:
        assert not any(dot(g.tau(y, a), v) for v in g.basis + [g.circle])
    return len(cycles)


class ChordGraph(StarGraph):
    """A cubic multigraph with a fixed matching of chords."""

    def __init__(self, pairs):
        n = self.n = 2 * len(pairs)
        self.circle = (1 << n) - 1
        self.free = list(range(n, n + len(pairs)))
        chord = {x: e for e, pair in zip(self.free, pairs) for x in pair}
        self.orders = [[(i - 1) % n, i, chord[i]] for i in range(n)]
        self.basis = [(1 << e) | ((1 << b) - (1 << a))
                      for e, (a, b) in zip(self.free, pairs)]


def matchings(sites):
    if not sites:
        yield []
        return
    for j, x in enumerate(sites[1:], 1):
        for rest in matchings(sites[1:j] + sites[j + 1:]):
            yield [(sites[0], x)] + rest


def degree(table):
    coeff = table[:]
    for i in range(len(coeff).bit_length() - 1):
        for x in range(len(coeff)):
            if bit(x, i):
                coeff[x] ^= coeff[x ^ (1 << i)]
    return max(x.bit_count() for x, a in enumerate(coeff) if a)


def test_chords(rng, pairs, planted=0):
    g = ChordGraph(pairs)
    t = len(pairs)
    twists = rng.getrandbits(3 * t)
    for p in g.basis[:planted]:
        twists ^= p & g.tau(p, twists)
    for i in range(planted, t):
        rows = g.rows(g.circle, twists)
        before = rank(rows)
        rows[i] ^= 1 << i
        if rank(rows) > before:
            twists ^= 1 << g.free[i]
    assert rank(g.rows(g.circle, twists)) == t
    rows = [sum(dot(g.tau(x, twists), y) << j for j, y in enumerate(g.basis))
            for x in g.basis]
    assert not any(rows[:planted])
    q = t - rank(rows)
    extra = rng.getrandbits(g.n - 1) & rng.getrandbits(g.n - 1)
    choices = [0]
    for p in g.basis:
        choices.extend([v ^ p for v in choices])
    table = []
    for v in choices:
        red = g.circle ^ v
        table.append(int(rank(g.rows(red, twists)) == t))
        if table[-1]:
            assert len(list(g.components(red))) == 1
    assert table[0] and 2 * degree(table) <= 2 * t - q
    marked = [z if not v & extra else 0 for z, v in zip(table, choices)]
    w = max(i.bit_count() for i, z in enumerate(marked) if z)
    assert t - w <= degree(marked) <= degree(table) + extra.bit_count()
    return q


def test_chord_families(rng):
    counts = [test_chords(rng, pairs) for t in range(1, 6)
              for pairs in matchings(tuple(range(2 * t)))]
    print(f"{len(counts)} chord diagrams, {sum(q > 0 for q in counts)} positive coranks")
    for r in range(1, 5):
        word = [v for i in range(r) for v in (r + i, i, 2 * r + i, i)]
        word.extend(range(r, 3 * r))
        pairs = [tuple(i for i, y in enumerate(word) if y == x) for x in range(3 * r)]
        assert test_chords(rng, pairs, r) >= r
    print("4 planted chord diagrams up to 12 labels")


if __name__ == "__main__":
    rng = Random(20261212)
    test_small(rng)
    total = sum(test_completion(rng, r) for r in range(3, 26))
    print(f"23 diagonal completions up to 75 labels, {total} prescribed cycles")
    test_chord_families(rng)
