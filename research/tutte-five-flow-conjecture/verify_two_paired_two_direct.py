"""Exact product obstruction for two paired connectors and two direct wires."""

from functools import lru_cache
from itertools import combinations, product
import json
import lzma
from pathlib import Path

from verify_connected_seven_port import indicator, partitions
from verify_eight_port_tree_replacements import component_cutsets


def mask(indices):
    return sum(1 << i for i in indices)


def members(bits):
    while bits:
        first = bits & -bits
        yield first.bit_length() - 1
        bits ^= first


def rectangles(grid, values):
    """Envelopes for two cross-intersecting subsets of a grid."""
    full = mask(grid)
    out = {(full, 0), (0, full)}
    labels = {values[i]: i for i in grid}
    rows, cols = (sorted({key[j] for key in labels}) for j in range(2))
    assert len(rows) * len(cols) == len(labels)
    for coord, alphabet in enumerate((rows, cols)):
        for x in alphabet:
            line = mask(i for key, i in labels.items() if key[coord] == x)
            out.add((line, line))
    for (x, y), i in labels.items():
        cross = mask(k for (a, b), k in labels.items() if a == x or b == y)
        out.update(((1 << i, cross), (cross, 1 << i)))
    for x, y in combinations(rows, 2):
        for a, b in combinations(cols, 2):
            diag = (1 << labels[x, a]) | (1 << labels[y, b])
            anti = (1 << labels[x, b]) | (1 << labels[y, a])
            out.update(((diag, anti), (anti, diag)))
    return out


def forest_columns(words):
    result = []
    for part in partitions(6):
        blocks = [mask(block) for block in part]
        live = [i for i, w in enumerate(words) if indicator(w, part)]
        for shapes in product(*(component_cutsets(b) for b in blocks)):
            cuts = [tuple(members(m)) for shape in shapes for m in shape]
            result.append(tuple(i for i in live if all(
                sum(words[i][j] for j in c) % 5 for c in cuts)))
    return result


def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**i * v * determinant([
        r[:i] + r[i+1:] for r in rows[1:]
    ]) for i, v in enumerate(rows[0]))


def positive_circuits(columns):
    """Minimal positive dependencies for 16 columns of height three."""
    result = []
    for k in range(1, 5):
        for selected in combinations(range(16), k):
            rows = [tuple(columns[i][j] for i in selected) for j in range(3)]
            for minor in combinations(rows, k-1):
                coeff = [(-1)**i * determinant([
                    r[:i] + r[i+1:] for r in minor
                ]) for i in range(k)]
                if not any(coeff):
                    continue
                if (all(c > 0 for c in coeff) or all(c < 0 for c in coeff)) and all(
                        sum(x*y for x, y in zip(r, coeff)) == 0 for r in rows):
                    result.append(mask(selected))
                break
    return result


def check_ordinary(through, words, cols, cases):
    coordinates = [words[i][2::2] for i in through]
    inv = [0, 1, 3, 2, 4]

    def contrast(v):
        return int(v == 2) - int(v == 3)

    coeffs = [(contrast(y), contrast(z), contrast(z * inv[y] % 5))
              for y, z in coordinates]
    for j in range(len(cols[0])):
        for r in range(3):
            assert sum(cols[i][j] * coeffs[k][r] for k, i in enumerate(through)) == 0
    circuits = positive_circuits(coeffs)

    @lru_cache(None)
    def possible(bits):
        live = 0
        for c in circuits:
            if not c & ~bits:
                live |= c
        return live

    order = {v: i for i, v in enumerate(coordinates)}
    envelopes = set()
    for a, b in cases:
        for swap, flip_y, flip_z in product((0, 1), repeat=3):
            perm = []
            for y, z in coordinates:
                pair = ((-y if flip_y else y) % 5, (-z if flip_z else z) % 5)
                perm.append(order[pair[::-1] if swap else pair])
            aa, bb = (mask(perm[i] for i in members(t)) for t in (a, b))
            envelopes.update(((aa, bb), (bb, aa)))

    for p, q in rectangles(range(16), coordinates):
        a, b = possible(p), possible(q)
        assert not a or not b or any(not (a & ~x or b & ~y)
                                      for x, y in envelopes)
    return len(circuits)


def main():
    words = [(1, *w) for w in product(range(1, 5), repeat=5)
             if (1 + sum(w)) % 5 == 0]
    parts = partitions(6)
    cols = [[indicator(w, p) for p in parts] for w in words]
    forests = forest_columns(words)
    sums = [[sum(cols[i][j] for i in f) for j in range(len(cols[0]))] for f in forests]
    sectors = sorted({(w[1], (w[2]+w[3]) % 5) for w in words})
    grids = [[i for i, w in enumerate(words)
              if (w[1], (w[2]+w[3]) % 5) == sector] for sector in sectors]
    values = [w[2::2] for w in words]
    options = []
    for grid in grids:
        full = mask(grid)
        options.append(sorted((full ^ a, full ^ b)
                              for a, b in rectangles(grid, values)))
    through = grids[sectors.index((4, 0))]
    source = Path(__file__).with_name('two_paired_two_direct_certificates.json.xz')
    with lzma.open(source, 'rt') as f:
        data = json.load(f)
    assert len(words) == 205 and len(cols[0]) == 41 and len(forests) == 175
    circuits = check_ordinary(through, words, cols, [(d['a'], d['b']) for d in data])
    ends = splits = identities = 0
    for d in data:
        supports = []
        for caps, extra, gone in d['certs']:
            assert caps and all(v > 0 for _, v in caps + extra)
            assert all(0 <= i < len(sums) for i, _ in caps)
            assert all(0 <= i < len(words) for i, _ in extra + gone)
            for j in range(len(cols[0])):
                assert (sum(v * sums[i][j] for i, v in caps)
                        + sum(v * cols[i][j] for i, v in extra)
                        == sum(v * cols[i][j] for i, v in gone))
            supports.append(mask(i for i, v in gone if v))
        identities += len(supports)

        def verify(node, zero_a, zero_b, used):
            nonlocal ends, splits
            i, child = node
            if i < 0:
                assert i in (-1, -2) and 0 <= child < len(supports)
                forbidden = zero_a if i == -1 else zero_b
                assert not supports[child] & ~forbidden
                ends += 1
                return
            assert 0 <= i < len(grids) and i not in used
            assert len(child) == len(options[i])
            splits += 1
            for n, (x, y) in zip(child, options[i]):
                verify(n, zero_a | x, zero_b | y, used | {i})

        a, b = (mask(through[i] for i in range(16) if not bits >> i & 1)
                for bits in (d['a'], d['b']))
        verify(d['tree'], a, b, {sectors.index((4, 0))})
    print(f'{circuits} ordinary positive circuits; {identities} integer identities; '
          f'{splits} grid splits and {ends} refuted leaves; {len(forests)} forest caps.')


if __name__ == '__main__':
    main()
