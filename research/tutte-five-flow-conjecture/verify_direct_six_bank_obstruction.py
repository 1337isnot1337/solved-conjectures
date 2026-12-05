"""Verify two independent six-port partition laws and their smaller closures."""

from itertools import combinations, permutations, product

from verify_connected_seven_port import indicator, partitions
from verify_two_paired_two_direct import forest_columns


def orbit(p):
    return min(tuple(sorted(tuple(sorted((sign*i + k) % 6 for i in block))
                            for block in p)) for sign in (-1, 1) for k in range(6))


def rank_mod(rows):
    basis = {}
    for r in rows:
        row = list(r)
        for j in sorted(basis):
            row = [(x-row[j]*v) % 101 for x, v in zip(row, basis[j])]
        if any(row):
            j = next(i for i, x in enumerate(row) if x)
            basis[j] = [x * pow(row[j], -1, 101) % 101 for x in row]
    return len(basis)


def main():
    words = [(1, *w) for w in product(range(1, 5), repeat=5) if (1+sum(w)) % 5 == 0]
    parts = partitions(6)
    leaders = sorted({orbit(p) for p in parts})
    # Sums over DISTINCT partitions in each dihedral orbit in lexicographic order.
    coef = [
        (-1, 0, -1, -1, -4, 0, 0, 2, 6, -1, 8, -13),
        (-1, 6, -1, -1, 20, 0, 6, -4, -18, -1, -4, 47),
    ]
    assert len(leaders) == len(coef[0]) == len(coef[1])
    orbit_indices = [leaders.index(orbit(p)) for p in parts]
    functions = [[sum(c[j] * indicator(w, p) for p, j in zip(parts, orbit_indices))
                  for w in words] for c in coef]
    a, b = functions
    assert all(min(x, y) == 0 < max(x, y) for x, y in zip(a, b))
    assert [sum(t > 0 for t in f) for f in functions] == [99, 106]
    homogeneous = [i for i, w in enumerate(words) if set(w) <= {1, 4}]
    assert len(homogeneous) == 10 and not any(a[i] for i in homogeneous)
    caps = forest_columns(words)
    assert [min(sum(f[i] for i in cap) for cap in caps) for f in functions] == [18, 144]
    four = [(1, *v) for v in product(range(1, 5), repeat=3) if (1+sum(v)) % 5 == 0]
    fourcols = [[indicator(v, p) for p in partitions(4)] for v in four]
    assert all(rank_mod(fourcols[:i]+fourcols[i+1:]) == 4 for i in range(len(four)))
    for pair in combinations(range(6), 2):
        rest = [i for i in range(6) if i not in pair]
        for f, zeros in zip(functions, (1, 0)):
            count = dict.fromkeys(four, 0)
            for w, n in zip(words, f):
                if (w[pair[0]] + w[pair[1]]) % 5 == 0:
                    inv = pow(w[rest[0]], -1, 5)
                    count[tuple(w[i]*inv % 5 for i in rest)] += n
            assert sum(v == 0 for v in count.values()) == zeros
    minima = [[None, None] for _ in functions]
    for order in permutations(range(6)):
        totals = [[0, 0] for _ in functions]
        for j, w in enumerate(words):
            vals = [w[i] for i in order]
            for column, v in enumerate((vals[:4]+[sum(vals[4:]) % 5], vals)):
                if 0 in v:
                    continue
                seen = set()
                q = 0
                for x in v:
                    q = (q+x) % 5
                    seen.add(q)
                for i, f in enumerate(functions):
                    totals[i][column] += (5-len(seen))*f[j]
        for i in range(2):
            for j in range(2):
                x = minima[i][j]
                minima[i][j] = totals[i][j] if x is None else min(x, totals[i][j])
    assert minima == [[468, 522], [1872, 1728]]
    print('Complementary supports 99 and 106; all 175 forests; all detached pairs; '
          'all cyclic orders of the pentagon and hexagon.')


if __name__ == '__main__':
    main()
