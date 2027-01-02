"""An integer boundary matrix and an independent replay with ordinary graph counts."""

from itertools import combinations, product


PORTS = tuple(range(8))
FORBIDDEN = {(0, 1), (2, 3), (4, 5), (6, 7)}
BANK = frozenset(range(4))
WORDS = [frozenset({port}) for port in PORTS]
WORDS += [frozenset((0, *triple)) for triple in combinations(PORTS[1:], 3)]


def candidate_caps():
    edges = [edge for edge in combinations(PORTS, 2) if edge not in FORBIDDEN]
    yield ()
    for edge in edges:
        yield (edge,)
    for first, second in combinations(edges, 2):
        used = frozenset(first + second)
        if len(used) == 4 and used not in (BANK, frozenset(PORTS) - BANK):
            yield (first, second)


def cap_row(cap):
    return [int(all((a in word) != (b in word) for a, b in cap)) for word in WORDS]


def choose_basis():
    basis = {}
    chosen = []
    for cap in candidate_caps():
        row = cap_row(cap)
        for col in sorted(basis):
            coeff = row[col]
            row = [(a - coeff * b) % 101 for a, b in zip(row, basis[col])]
        if not any(row):
            continue
        pivot = next(i for i, x in enumerate(row) if x)
        inv = pow(row[pivot], -1, 101)
        basis[pivot] = [x * inv % 101 for x in row]
        chosen.append(cap)
        if len(chosen) == len(WORDS):
            return chosen
    raise AssertionError('cap family has deficient rank')


def determinant(matrix):
    """Bareiss elimination over the integers, including exact division checks."""
    rows = [row[:] for row in matrix]
    n = len(rows)
    divisor = sign = 1
    for k in range(n - 1):
        pivot_row = next(j for j in range(k, n) if rows[j][k])
        if pivot_row != k:
            rows[k], rows[pivot_row] = rows[pivot_row], rows[k]
            sign = -sign
        pivot = rows[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = rows[i][j] * pivot - rows[i][k] * rows[k][j]
                rows[i][j], remainder = divmod(numerator, divisor)
                assert not remainder
        divisor = pivot
    return sign * rows[-1][-1]


def native_counts(n, edges):
    count = 0
    incidence = [0] * n

    def orient(i):
        nonlocal count
        if i == len(edges):
            count += all(x % 3 == 0 for x in incidence)
            return
        a, b = edges[i]
        for sign in (-1, 1):
            incidence[a] += sign
            incidence[b] -= sign
            orient(i + 1)
            incidence[a] -= sign
            incidence[b] += sign

    orient(0)
    return count


def check_native(caps):
    # The K6 puncture is K4 with two ports on each vertex, one from each root.
    ordinary = list(combinations(range(4), 2))
    response = [0] * len(WORDS)
    for signs in product((-1, 1), repeat=len(ordinary)):
        divergence = [0] * 4
        for (a, b), sign in zip(ordinary, signs):
            divergence[a] += sign
            divergence[b] -= sign
        for j, word in enumerate(WORDS):
            if all((divergence[i] + (2 if 2*i in word else 0)
                    + (2 if 2*i+1 in word else 0) - 2) % 3 == 0 for i in range(4)):
                response[j] += 2  # Both global signs.

    def capped_count(cap):
        used = {v for pair in cap for v in pair}
        edges = ordinary + [(a//2, b//2) for a, b in cap]
        edges += [(i//2, 4) for i in PORTS if i not in used]
        for mask in range(1, 1 << 4):
            crossing = sum(((mask >> a) ^ (mask >> b)) & 1 for a, b in edges)
            assert crossing >= 4
        return native_counts(5, edges)

    for cap in caps:
        assert capped_count(cap) == sum(a*b for a, b in zip(cap_row(cap), response))
    root = (0, 2, 4, 6)
    modes = [((root[0], root[i]), tuple(root[j] for j in range(1, 4) if j != i))
             for i in range(1, 4)]
    smaller = [capped_count(())] + [capped_count(cap) for cap in modes]
    full = native_counts(6, list(combinations(range(6), 2)))
    assert 2 * full == 2 * smaller[0] - sum(smaller[1:])
    print('K6 full count and four smaller counts:', full, smaller)


if __name__ == '__main__':
    caps = choose_basis()
    det = determinant([cap_row(cap) for cap in caps])
    assert det % 101
    print('Basis size, signed determinant, residue mod 101:', len(caps), det, det % 101)
    check_native(caps)
