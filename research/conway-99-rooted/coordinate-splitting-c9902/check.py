"""Check the finite residue and lift tables with integer arithmetic only."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod

EDGES = [(i, j) for i, j in combinations(range(14), 2) if i // 2 != j // 2]
STARS = [[e for e, pair in enumerate(EDGES) if i in pair] for i in range(14)]
# key = constant s followed by the seven (b_i, t_i) in lexicographic order.
# Letters a,...,e encode b_i=0,...,4, and upper case means t_i=1.
# Charge witnesses. The default is zero.
CHARGES = {
    "1aabbbbb": 1, "1abbbbDD": 1, "1bbbDDDD": 1, "0bbbdddd": 1,
    "0acccddd": -1, "1aaEEEEE": -1, "0Bccccdd": 1, "0ABccddE": 1,
    "1bbbbbbE": -1, "1bbbbbbe": 4, "1bbbbbCD": 4, "1CCdddde": 2,
}


def representatives():
    for axes in combinations_with_replacement(product(range(5), range(2)), 7):
        if sum(b for b, t in axes) % 5:
            continue
        opposite = tuple(sorted((-b % 5, t) for b, t in axes))
        size = factorial(7) // prod(factorial(n) for n in Counter(axes).values())
        size *= 2 ** sum(t for b, t in axes)
        for s in (0, 1):
            if s == 0 and axes > opposite:
                continue
            name = str(s) + ''.join(('ABCDE' if t else 'abcde')[b] for b, t in axes)
            a = [(5*s + sign*5*t + 3*b) % 15 for b, t in axes for sign in (1, -1)]
            yield name, a, size * (2 if s or opposite != axes else 1)


def star_minimum(row):
    row = sorted((x % 15 for x in row), reverse=True)
    k, rem = divmod(sum(row), 15)
    assert rem == 0
    return sum((x - 15*(i < k))**2 for i, x in enumerate(row))


def lift(name, a, height):
    q = CHARGES.get(name, 0)
    v = [(15*q - 2*r + 15) % 30 - 15 for r in a]
    if name == "1CCdddde":
        v[1] += 30
        v[3] += 30
    s = sum(v)
    assert s % 10 == 0
    root = 2*q - s//10
    numerators = [4*u + v[i ^ 1] - s + 15*q for i, u in enumerate(v)]
    assert all(h % 30 == 0 for h in numerators)
    anchors = [h//30 for h in numerators]
    assert sum(anchors) == 3*root + q
    assert all((v[i]+v[j]+2*a[i]+2*a[j]) % 30 == 0 for i, j in EDGES)
    cost, rem = divmod(120*height + sum((v[i]+v[j])**2 for i, j in EDGES), 900)
    assert rem == 0
    total = root**2 + sum(h*h for h in anchors) + cost
    rows = [3*h + q - root - anchors[i ^ 1] for i, h in enumerate(anchors)]
    assert all(30*rows[i] == 11*u+s-v[i ^ 1] for i, u in enumerate(v))
    print(name, height, 'q', q, 'norm', total, 'root', root, 'outer', cost, 'rows', rows)
    if 2*cost < sum(map(abs, rows)):
        return 'star'
    if q == 0 and total < 12:
        return 'neutral'
    if abs(q) == 1 and total in (11, 13):
        return 'charge one'
    if name == '0aaaabCC':
        assert (q, total, root, cost) == (0, 12, 0, 8)
        assert anchors.count(1) == 2 and rows.count(3) == 2
        return 'two stars'
    assert 2*cost == sum(map(abs, rows))
    if name == '1aBBddde':
        assert (q, cost) == (0, 10)
        assert [i for i, h in enumerate(rows) if h > 0] == [2, 4]
        assert rows[2] == rows[4] == anchors[2] == anchors[4] == 1
        return 'one positive'
    if name == '1CCdddde':
        assert (q, cost) == (2, 16)
        assert rows == [0, 8]*2 + [2]*8 + [0]*2
        assert anchors == [0, 2]*2 + [0]*8 + [-1]*2
        return 'two doubles'
    return 'remaining'


def block_patterns():
    # Store 15 times the projected value in each of the 21 blocks.
    axes = range(7)
    edges = list(combinations(axes, 2))
    seen = {}
    counts = Counter()

    def add(kind, weights, height):
        degrees = [sum(x for e, x in weights.items() if i in e) for i in axes]
        total = sum(weights.values())
        projected = tuple(15*weights.get((i, j), 0) - 3*(degrees[i]+degrees[j]) + total
                          for i, j in edges)
        assert 4*sum(x*x for x in projected) == 30*height
        for sign in (1, -1):
            key = tuple(sign*x for x in projected)
            assert key not in seen
            seen[key] = kind
            counts[kind] += 1

    for e in edges:
        add('single', {e: 1}, 20)
    for e, f in combinations(edges, 2):
        if set(e).isdisjoint(f):
            add('difference', {e: 1, f: -1}, 36)
        else:
            add('two-star', {e: 1, f: 1}, 32)
    for trio in combinations(axes, 3):
        add('triangle', dict.fromkeys(combinations(trio, 2), 1), 36)
        for i in axes:
            if i not in trio and min(set(axes)-{i}) in trio:
                add('three-star', {tuple(sorted((i, j))): 1 for j in trio}, 36)
    assert counts == {'single': 42, 'two-star': 210, 'triangle': 70,
                      'three-star': 140, 'difference': 210}
    print('Distinct signed projections', dict(counts))


def main():
    count = total = 0
    hits = Counter()
    remaining = {}
    for name, a, weight in representatives():
        count += 1
        total += weight
        w = [a[i] + a[j] for i, j in EDGES]
        h = sum(x*x for x in w)
        lower = sum(star_minimum(w[e] for e in star) for star in STARS)
        for height in range(1, 43):
            if lower <= 60*height and (h + 30*height) % 450 == 0:
                reason = lift(name, a, height)
                hits[reason] += 1
                if reason == 'remaining':
                    assert name not in remaining
                    remaining[name] = height
    assert remaining == {
        '1aabbbbb': 20, '1addddee': 32, '0aaabbee': 36, '0acccddd': 36,
        '0bbbdddd': 36, '1aaEEEEE': 40, '0Bccccdd': 40, '1Addddee': 42,
        '0ABccddE': 42,
    }
    assert count == 3488 and total == 3**8 * 5**6
    print('Checked', count, 'orbits covering', total, 'residues.', dict(hits))
    block_patterns()


if __name__ == '__main__':
    main()
