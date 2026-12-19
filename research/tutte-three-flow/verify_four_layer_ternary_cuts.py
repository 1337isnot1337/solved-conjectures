"""Check the four-layer cut, minimal rank loss and square matching counts."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product

from verify_atomic_ternary_splitting import all_supported_flows, proper_subsets


def representative(value):
    return (value + 1) % 3 - 1


def canonical_rows(matrix):
    return tuple(sorted({row if next(v for v in row if v) == 1
                         else tuple(-v for v in row) for row in matrix}))


def matrix_for_pair(x, y, partition):
    layers = (x, y, tuple(map(representative, (a + b for a, b in zip(x, y)))),
              tuple(map(representative, (a - b for a, b in zip(x, y)))))
    pieces = [(layer, mask) for layer, word in enumerate(layers) for mask in partition(word)]
    matrix = [tuple(layers[layer][i] if mask & (1 << i) else 0 for layer, mask in pieces)
              for i in range(len(x))]
    return matrix, tuple(layer for layer, _ in pieces)


@cache
def satisfies(rows):
    if not rows:
        return True
    for signs in product((-1, 1), repeat=len(rows[0])):
        if all(sum(v * s for v, s in zip(row, signs)) % 3 for row in rows):
            return True
    return False


def colored_cut(rows, layers):
    # Ordered coordinates are actual part columns. The last layer uses negative labels.
    vertices = [index for index, layer in enumerate(layers) if layer]
    triples = []
    arcs = []
    for row in rows:
        part = {layers[j]: j for j, value in enumerate(row) if value}
        if 0 not in part:
            triples.append(tuple(part.values()))
        else:
            tail, head = (2, 3) if 1 not in part else (3, 1) if 2 not in part else (1, 2)
            arcs.append((part[0], part[tail], part[head]))
    for bits in product((-1, 1), repeat=len(vertices)):
        side = dict(zip(vertices, bits))
        if any(len({side[j] for j in triple}) == 1 for triple in triples):
            continue
        forced = {}
        for color, tail, head in arcs:
            crossing = side[head] - side[tail]
            if crossing and forced.setdefault(color, crossing) != crossing:
                break
        else:
            return True
    return False


def rank_and_determinant(rows, modulo_three=False):
    def normal(value):
        return value % 3 if modulo_three else Fraction(value)

    mat = [[normal(v) for v in row] for row in rows]
    r, det = 0, 1
    for j in range(len(rows[0])):
        pivot = next((i for i in range(r, len(mat)) if mat[i][j]), None)
        if pivot is None:
            continue
        if pivot != r:
            mat[pivot], mat[r] = mat[r], mat[pivot]
            det = -det
        value = mat[r][j]
        det *= value
        inv = pow(value, -1, 3) if modulo_three else 1 / value
        for i in range(r + 1, len(mat)):
            factor = mat[i][j] * inv
            mat[i] = [normal(u - factor * v) for u, v in zip(mat[i], mat[r])]
        r += 1
    return r, int(det) if r == len(rows) == len(rows[0]) else 0


def check_core(rows, layers):
    core = list(rows)
    for row in rows:
        rest = tuple(other for other in core if other != row)
        if not satisfies(rest):
            core = list(rest)
    assert all(satisfies(tuple(other for other in core if other != row)) for row in core)
    used = [j for j in range(len(layers)) if any(row[j] for row in core)]
    missing = [set(range(4)) - {layers[j] for j in used if row[j]} for row in core]
    assert set.union(*missing) == set(range(4))
    literal = [tuple(row[j] for j in used) for row in core]
    assert rank_and_determinant(literal)[0] == len(used)
    assert rank_and_determinant(literal, modulo_three=True)[0] <= len(used) - 2
    for block in combinations(literal, len(used)):
        assert rank_and_determinant(block)[1] % 9 == 0
    if len(literal) == len(used):
        matchings = sum(all(row[j] for row, j in zip(literal, perm))
                        for perm in permutations(range(len(used))))
        assert matchings == abs(rank_and_determinant(literal)[1])
    return len(core), len(used)


def test_graph(edges):
    by_support = all_supported_flows(edges)
    flows = {w for records in by_support.values() for w in records}

    @cache
    def partition(word):
        mask = sum(1 << i for i, value in enumerate(word) if value)
        if not mask:
            return ()
        if len(by_support[mask]) == 2:
            return (mask,)
        for subset in proper_subsets(mask):
            part = tuple(value if subset & (1 << i) else 0 for i, value in enumerate(word))
            if part in flows:
                rest = tuple(a - b for a, b in zip(word, part))
                return partition(part) + partition(rest)
        raise AssertionError("a non-atomic ternary flow must split")

    result = Counter()
    seen = set()
    for x in sorted(flows):
        for y in sorted(flows):
            if any(a == b == 0 for a, b in zip(x, y)):
                continue
            matrix, layers = matrix_for_pair(x, y, partition)
            rows = canonical_rows(matrix)
            result["pairs"] += 1
            if (rows, layers) not in seen:
                seen.add((rows, layers))
                assert satisfies(rows) == colored_cut(rows, layers)
                if not satisfies(rows):
                    check_core(rows, layers)
                    result["obstructed systems"] += 1
            result["successful pairs"] += satisfies(rows)
    result["distinct systems"] = len(seen)
    return result


if __name__ == "__main__":
    wheel = [(0, i) for i in range(1, 6)] + [(i, i % 5 + 1) for i in range(1, 6)]
    for name, graph in (("five-rim wheel", wheel), ("K4", list(combinations(range(4), 2))),
                        ("five parallel edges", [(0, 1)] * 5),
                        ("doubled triangle", [(0, 1), (0, 2), (1, 2)] * 2)):
        print(name, dict(sorted(test_graph(graph).items())))
