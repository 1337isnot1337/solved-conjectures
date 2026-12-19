"""Exact checks for the 99-coordinate Seidel code. Run with Python 3."""
from collections import Counter
from itertools import product
from pathlib import Path

LABELS = range(1, 7)


def compositions(total, parts):
    if parts == 1:
        yield (total,)
    else:
        for x in range(total + 1):
            for tail in compositions(total - x, parts - 1):
                yield (x,) + tail


def normalize(n):
    # Orbits under multiplying every symbol by the same nonzero scalar.
    c = 4 * sum(i * n[i] for i in LABELS) % 7
    if c:
        return tuple(n[c * i % 7] for i in LABELS)
    return max(tuple(n[k * i % 7] for i in LABELS) for k in LABELS)


def possible(n, a, d, c, p=7):
    """Test the nonzero singleton bound among the bins at one vertex."""
    for b in range(1, p):
        if d[b] > n[b] - (a == b):
            return False
    available = [2 * (n[b] - (a == b)) - d[b] for b in range(1, p)]
    budget = sum(available)
    for j in range(p):
        r = (c - a - (p + 1) // 2 * j) % p
        if r:
            budget -= d[j] + max(0, d[j] - available[r - 1])
    return budget >= 0


def profiles(n):
    c = 4 * sum(i * n[i] for i in LABELS) % 7
    rows = {i: [] for i in range(7) if n[i]}
    for m in product(*(range(t + 1) for t in n[1:])):
        if sum(m) > 14:
            continue
        d = (14 - sum(m),) + m
        a = (2 * c - 2 * sum(i * d[i] for i in LABELS)) % 7
        if a in rows and possible(n, a, d, c):
            rows[a].append(d)
    return rows


def summand(cut, a, d):
    value = 0
    for kind, i, j, coefficient in cut:
        if kind == 'N':
            term = d[i]
        elif kind == 'E':
            term = (a == i) * d[j] - (a == j) * d[i]
        else:
            assert kind == 'P'
            term = d[i] * (d[j] - (i == j)) + (a == i) * d[j]
        value += coefficient * term
    return value


def prescribed(cut, n, k=14):
    value = 0
    for kind, i, j, coefficient in cut:
        if kind == 'N':
            value += coefficient * k * n[i]
        if kind == 'P':
            value += coefficient * 2 * n[i] * (n[j] - (i == j))
    return value


def parse(terms):
    cut = []
    for token in terms.split():
        name, value = token.split('=')
        kind = name[0]
        assert (kind == 'N' and len(name) == 2) or (kind in 'EP' and len(name) == 3)
        i, j = int(name[1]), int(name[-1])
        assert i in LABELS and j in LABELS
        cut.append((kind, i, j, int(value)))
    return cut


def load():
    cuts = {}
    lines = Path(__file__).with_name('cuts.txt').read_text().splitlines()
    for line in lines:
        terms, cases = line.split(' : ')
        cut = parse(terms)
        for word in cases.split():
            key = tuple(int(ch, 16) for ch in word)
            assert len(key) == 6 and key not in cuts
            cuts[key] = cut
    print(len(lines), 'directions,', len(cuts), 'individual certificates')
    return cuts


def census():
    cuts = load()
    survivors = set()
    empty = tested = 0
    for weight in range(1, 16):
        for key in compositions(weight, 6):
            n = (99 - weight,) + key
            if normalize(n) != key:
                continue
            tested += 1
            rows = profiles(n)
            if not all(rows.values()):
                empty += 1
            elif key in cuts:
                cut = cuts.pop(key)
                low = sum(n[a] * min(summand(cut, a, d) for d in choices)
                          for a, choices in rows.items())
                assert low > prescribed(cut, n), (key, low, prescribed(cut, n))
            else:
                survivors.add(key)
                print(weight, key)
    assert not cuts
    print(tested, 'normalized histograms,', empty, 'missing a profile,',
          len(survivors), 'left')
    assert len(survivors) == 13
    assert {key for key in survivors if sum(key) <= 14} == {
        (9, 0, 0, 0, 0, 0), (6, 0, 0, 0, 0, 6),
        (6, 1, 0, 0, 1, 6), (7, 0, 0, 0, 0, 7)}
    def isotropic_after_centering(n):
        mass = sum(i * v for i, v in enumerate(n, 1))
        return (sum(i*i*v for i, v in enumerate(n, 1)) - mass*mass) % 7 == 0
    assert {key for key in survivors if isotropic_after_centering(key)} == {
        (7, 0, 0, 0, 0, 7), (0, 1, 0, 14, 0, 0), (3, 0, 6, 0, 6, 0)}
    signed = []
    for b in range(15):
        if normalize((84, 14-b, 0, 0, 1, 0, b)) in survivors:
            signed.append(b)
    assert signed == [0, 10]
    print('signed star exceptions', signed)


def equality():
    """Three nonzero label classes in the affine positive-eigenvector case."""
    n = (84, 3, 6, 6, 0, 0, 0)
    cut = parse('N1=1 N3=-7 E12=-1 E23=-3 P11=7 P12=-4 P13=-6 P22=1 P23=8 P33=4')
    offsets = (-1, 4, 1, 2)
    z = (0, 3, 2, 1)
    assert prescribed(cut, n) + sum(x*y for x, y in zip(n, offsets)) == 0
    zeros = set()
    tested = 0
    for i in range(4):
        for a, b, c in product(*(range(n[j] + (i != j)) for j in (1, 2, 3))):
            if a + b + c > 14 or 3*a + 2*b + c != 3*z[i] + 3:
                continue
            tested += 1
            value = summand(cut, i, (14-a-b-c, a, b, c)) + offsets[i]
            assert value >= 0
            if value == 0:
                zeros.add((i, a, b, c))
    assert zeros == {(0, 0, 1, 1), (0, 1, 0, 0), (1, 2, 2, 2),
                     (2, 1, 3, 0), (3, 1, 0, 3)}
    print(tested, 'affine profiles,', len(zeros), 'zero scores')


def rook_control():
    """Use every ternary kernel word of the nine-vertex rook graph."""
    grid = list(product(range(3), repeat=2))
    adj = [[j for j, y in enumerate(grid) if sum(a == b for a, b in zip(x, y)) == 1]
           for x in grid]
    cuts = [parse(f'{k}{i}{j}') for i in (1, 2)
            for k, j in [('N', '=1')] + [(s, f'{t}=1') for s in 'EP' for t in (1, 2)]]
    count = 0
    for word in product(range(3), repeat=9):
        c = 2 * sum(word) % 3
        if any((word[i] + 2*sum(word[j] for j in v) - sum(word)) % 3
               for i, v in enumerate(adj)):
            continue
        n = Counter(word)
        rows = [(word[i], Counter(word[j] for j in v)) for i, v in enumerate(adj)]
        assert all(possible(n, a, d, c, 3) for a, d in rows)
        for cut in cuts:
            assert sum(summand(cut, a, d) for a, d in rows) == prescribed(cut, n, 4)
        count += 1
    assert count > 1
    print('rook control,', count, 'kernel words')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    rook_control()
    equality()
    census()
