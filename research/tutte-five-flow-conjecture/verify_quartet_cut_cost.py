"""Compare native quartet cut costs, actual cotree flows and residual path minors."""

from collections import Counter
from itertools import combinations, product
from random import Random

from verify_two_site_dipole_correlations import flows
from verify_two_subdivision_signing_sectors import ODD, prism, signing


def subdivide(n, edges, pairs):
    marks = [edge for pair in pairs for edge in pair]
    assert len(marks) == len(set(marks))
    mid = {edge: n + i for i, edge in enumerate(marks)}
    arms, old = [], []
    for idx, (u, v) in enumerate(edges):
        segments = [(u, mid[idx]), (mid[idx], v)] if idx in mid else [(u, v)]
        arms.extend(segments)
        old.extend([idx] * len(segments))
    return arms, old, [(mid[f], mid[g]) for f, g in pairs]


def cut_data(n, edges, pairs):
    data = []
    for shore in range(1 << n):
        inside = [((shore >> u) & 1) + ((shore >> v) & 1) for u, v in edges]
        diff = tuple(inside[f] - inside[g] for f, g in pairs)
        h = sum((inside[f] == 1) + (inside[g] == 1) for f, g in pairs)
        split = sum(0 < inside[f] + inside[g] < 4 for f, g in pairs)
        assert sum(map(abs, diff)) + h == 2 * split
        data.append((shore, 3 * inside.count(1), diff, h, split))
    return data


def cut_support(positive, words, data):
    signs = set(words)
    all_signs = True
    native = True
    for shore, three_width, diff, h, split in data:
        bias = 5 * (2 * (positive & shore).bit_count() - shore.bit_count())
        native &= abs(bias) <= three_width
        all_signs &= abs(bias) + 2 * split <= three_width
        signs = {word for word in signs
                 if abs(bias + sum(s * d for s, d in zip(word, diff))) <= three_width - h}
    assert all_signs == (len(signs) == len(words))
    return signs, native


def physical_support(n, arms, joins):
    """Read join signs and all old windings from actual modular circulations."""
    k = len(joins)
    sites = n + 2 * k
    result = Counter()
    for values, stars in flows(sites, arms + joins, [0] * sites):
        current = [ODD[a] for a in values[-k:]]
        if any(abs(a) != 3 for a in current):
            continue
        word = tuple(a // 3 for a in current)
        signs = signing(stars)
        for s, (tail, head) in zip(word, joins):
            assert ((signs >> tail) & 1) == (s == 1)
            assert ((signs >> head) & 1) == (s == -1)
        result[signs % (1 << n), word] += 1
    return result


PRIME = 2147483647


def reduce_rows(matrix, size):
    """Gauss-Jordan over the prime field; return false if the left block is singular."""
    for i in range(size):
        pivot = next((j for j in range(i, size) if matrix[j][i]), None)
        if pivot is None:
            return False
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        row = matrix[i]
        inv = pow(row[i], -1, PRIME)
        row[i:] = [inv * x % PRIME for x in row[i:]]
        for j, other in enumerate(matrix):
            if j != i and other[i]:
                a = other[i]
                other[i:] = [(x - a * y) % PRIME for x, y in zip(other[i:], row[i:])]
    return True


def transfer_support(n, arms, old, joins, native, words):
    """Specialize each slot adjacency; compute all entrance-to-exit block minors."""
    slots = []
    for (u, v), idx in zip(arms, old):
        a = ODD[native[idx]]
        slots.extend([(u, v)] * ((3-a) // 2))
        slots.extend([(v, u)] * ((3+a) // 2))
    terminals = [v for pair in joins for v in pair]
    assert terminals == list(range(n, n + len(terminals)))
    exits = len(terminals)
    entrances = {z: [len(slots) + 2*i, len(slots) + 2*i+1] for i, z in enumerate(terminals)}
    exit_id = {z: len(slots) + 2*exits + i for i, z in enumerate(terminals)}
    size = len(slots) + 3*exits
    matrix = [[0] * (size + exits) for _ in range(size)]
    for i, row in enumerate(matrix):
        row[i] = 1
    for i, z in enumerate(terminals):
        matrix[exit_id[z]][size + i] = 1
    random = Random(362)
    for i, (_, v) in enumerate(slots):
        for j, (u, _) in enumerate(slots):
            if u == v:
                matrix[i][j] = -random.randrange(1, PRIME) % PRIME
        if v in exit_id:
            matrix[i][exit_id[v]] = -random.randrange(1, PRIME) % PRIME
    for z in terminals:
        for i in entrances[z]:
            for j, (u, _) in enumerate(slots):
                if u == z:
                    matrix[i][j] = -random.randrange(1, PRIME) % PRIME
            matrix[i][exit_id[z]] = -random.randrange(1, PRIME) % PRIME
    assert reduce_rows(matrix, size)
    result = set()
    for word in words:
        sources = [a if s == 1 else b for (a, b), s in zip(joins, word)]
        minor = [matrix[i][size:] for z in sources for i in entrances[z]]
        if reduce_rows(minor, exits):
            result.add(word)
    return result


def check(n, edges, pairs, tensor=False):
    data = cut_data(n, edges, pairs)
    arms, old, joins = subdivide(n, edges, pairs)
    physical = physical_support(n, arms, joins)
    native = {signing(stars): values for values, stars in flows(n, edges, [0] * n)}
    words = list(product((-1, 1), repeat=len(pairs)))
    counts = Counter()
    tensor_checked = False
    for subset in combinations(range(n), n // 2):
        positive = sum(1 << u for u in subset)
        expected, ordinary = cut_support(positive, words, data)
        actual = {word for word in words if physical[positive, word]}
        assert expected == actual and ordinary == (positive in native)
        counts['success'] += len(actual)
        counts['failure'] += len(words) - len(actual)
        counts['partial'] += 0 < len(actual) < len(words)
        counts['new'] += len(actual) if not ordinary else 0
        if tensor and ordinary and 0 < len(actual) < len(words) and not tensor_checked:
            assert transfer_support(n, arms, old, joins, native[positive], words) == actual
            counts['minors'] += len(words)
            tensor_checked = True
    assert not tensor or tensor_checked
    return counts


if __name__ == '__main__':
    total = Counter()
    k4 = list(combinations(range(4), 2))
    # All pairings of all four-edge subsets of K4; marks necessarily meet.
    for a, b, c, d in combinations(range(6), 4):
        for pairs in [((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))]:
            total.update(check(4, k4, pairs, tensor=pairs == ((0, 1), (2, 3))))
    total.update(check(4, k4, [(0, 1), (2, 3), (4, 5)], tensor=True))
    # Two distinct native marks can also share both old owners.
    doubled = [(0, 1), (0, 1), (2, 3), (2, 3), (0, 2), (1, 3)]
    total.update(check(4, doubled, [(0, 1), (2, 3), (4, 5)]))
    # Nonordinary bisections of these prism graphs can also be restored.
    total.update(check(6, prism(3), [(0, 3), (1, 4), (2, 5)]))
    total.update(check(8, prism(4), [(0, 4), (1, 5)]))
    assert all(total[key] > 0 for key in ('success', 'failure', 'partial', 'minors', 'new'))
    print(dict(total))
