"""Check the cyclic list constructions of slots.md on actual words."""

from collections import Counter
from itertools import chain, product
from random import Random

from check_half import verify


def arrange(types, links, m):
    # A path plus one blank starts at its first color and leads to the
    # color two past its last. Traverse those arcs in Euler order.
    color = {x: t for t, group in enumerate(types) for x in group}
    succ = dict(links)
    assert len(succ) == len(set(succ.values())) == len(links)
    arcs = [[], [], []]
    for x in sorted(set(color) - set(succ.values())):
        path = [x]
        while path[-1] in succ:
            path.append(succ[path[-1]])
        arcs[color[x]].append(path)

    circuit = []

    def visit(t):
        while arcs[t]:
            path = arcs[t].pop()
            visit((color[path[-1]] + 2) % 3)
            circuit.append(path + [None])

    visit(next(t for t in range(3) if arcs[t]))
    seq = list(chain.from_iterable(reversed(circuit)))
    if len(seq) != 3 * m:
        return None  # a cycle remained, or the auxiliary graph was disconnected
    i = color[seq[0]]
    seq = seq[-i:] + seq[:-i]
    assert all(x is None or j % 3 == color[x] for j, x in enumerate(seq))
    actual = [(x, y) for x, y in zip(seq, seq[1:] + seq[:1])
              if x is not None and y is not None]
    assert sorted(actual) == sorted(links)
    return list(zip(seq[::3], seq[1::3], seq[2::3]))


def insert(order, letter, adjacent, neighbors_first=False):
    if letter is None:
        return order
    first = [z for z in order if adjacent(z, letter) == neighbors_first]
    last = [z for z in order if adjacent(z, letter) != neighbors_first]
    return first + [letter] + last


def check(colors, edges, rounds, jobs, mode, p, stats):
    a, b, c = colors
    n = sum(map(len, colors))
    m = n // 2

    def edge(x, y):
        return (min(x, y), max(x, y)) in edges

    # A jobs have a delayed x, an advanced y, or both. In mixed
    # schedules the first job (-1) is the distinguished one.
    left = [x for x, y in jobs.values() if x is not None]
    right = [y for x, y in jobs.values() if y is not None]
    u = [x for x in a if x not in left]
    v = [y for y in b if y not in right]
    base, distinguished, early, free = a, [], None, []
    if mode:
        x, y = jobs[-1]
        rest = sorted((z for z in left if z != x), key=lambda z: z != p)
        distinguished = (rest + insert(v, x, edge) + insert(u, y, edge, True)
                         + [z for z in right if z != y])
        base = [z for z in reversed(distinguished) if z in a]
        if mode == 2:
            early = next(w for i, (_, t, w) in enumerate(rounds)
                         if w is not None and t not in b and rounds[(i + 1) % m][0] is None)
            free = [z for z in a if all(not edge(z, w) for w in c)]
            stats['common advance'] += bool(free)

    word = []
    for i, (instruction, late_b, late_c) in enumerate(rounds):
        prev = rounds[i - 1][2]
        x, y = jobs.get(instruction, (None, None))
        if mode and instruction == -1:
            row = distinguished
        elif x is not None and y is not None and edge(x, y):
            row = ([z for z in left if z != x] + insert(v, x, edge)
                   + insert(u, y, edge, True) + [z for z in right if z != y])
            stats['adjacent'] += 1
            stats['adjacent with outgoing link'] += late_b in b
        else:
            first = [z for z in base if z != x]
            if prev is not None:
                first = insert([z for z in first if z not in free], prev, edge)
                if prev != early:
                    first += free[::-1]
            row = insert(first, y, edge, True) + insert([z for z in b if z != y], x, edge)
            stats['nonadjacent'] += x is not None and y is not None
        word.extend(z for z in row if z != late_b)
        if late_c == early:
            word.extend(free)
        word.extend(insert([z for z in c if z != late_c],
                           late_b if late_b in b else None, edge))
    verify(word, n, m, edges)


def make_colors(a, b, c):
    return list(range(a)), list(range(a, a + b)), list(range(a + b, a + b + c))


def graph(colors, rng):
    a, b, c = colors
    prob = rng.choice([0, .2, .5, .8, 1])
    return {(i, j) for left, right in [(a, b), (b, c), (a, c)]
            for i, j in product(left, right) if rng.random() < prob}


def direct(colors, m, rng, stats, crown=False):
    a, b, c = colors
    if crown:
        links = list(zip(a, b[1:] + b[:1])) + [(b[0], c[0]), (c[0], a[0])]
        edges = set(product(a, b)) - set(zip(a, b)) | set(product(a + b, c))
    else:
        links = []
        for left, right in [(a, b), (b, c), (c, a)]:
            d = len(left) + len(right) - m
            links.extend(zip(rng.sample(left, d), rng.sample(right, d)))
        edges = graph(colors, rng)
        edges.update(tuple(sorted(pair)) for pair in links)
    rounds = arrange(colors, links, m)
    if rounds:
        check(colors, edges, rounds, {x: (x, None) for x in a}, 0, None, stats)
        stats['crown' if crown else 'basic'] += 1
    else:
        assert not crown

def mixed(colors, m, rng, stats, kind):
    a, b, c = colors
    edges = graph(colors, rng)
    # Generate instances satisfying the local hypotheses of the mixed
    # schedules. No search for optimal matchings is needed for these tests.
    mu = m + 1 - len(c)
    incoming = []
    if kind == 'cycles':
        # Mark four links, with g=1 and h_C=k.
        mu += 1
        left, right = a[:mu], b[4:mu]
        edges.update(zip(left, b))
        incoming = left[:2]
        p = left[2]
        count = rng.choice([0] + list(range(2, len(right) + 1)))
        group = right[:count]
        combined = list(zip(left[4:4 + count], group[1:] + group[:1]))
        edges.difference_update(combined)
        residual = list(zip(left[4 + count:], right[count:]))
        edges.update(product(left[4 + count:], right[count:]))
        chosen = residual.pop() if residual else (left[3], None)
        plain = [(x, None) for x in left[:4] if x != chosen[0]]
        pairs = [chosen] + plain + combined + residual
        mode = 1
    else:
        two = kind == 'tight'
        l = rng.randint(1, mu - int(two))
        left, right = a[:l], b[:mu - l]
        edges.update(zip(left, b[len(right):]))
        edges.update(zip(a[l:], right))
        if two:
            chosen = left[0], right[0]
            edges.add(chosen)
            p = None
        else:
            edges.difference_update(product(left, right))
            p = left[0]
            incoming = [p]
            chosen = rng.choice([(x, None) for x in left[1:]] + [(None, y) for y in right])
        pairs = ([chosen] + [(x, None) for x in left if x != chosen[0]]
                 + [(None, y) for y in right if y != chosen[1]])
        mode = 2
    edges.difference_update(product(a[len(left):], [y for y in b if y not in right]))

    jobs = {-i: pair for i, pair in enumerate(pairs, 1)}
    index = {x: j for j, (x, y) in jobs.items() if x is not None}
    extra = max(0, m - len(jobs) - len(b))
    dummy = list(range(2 * m + 1, 2 * m + 1 + extra))
    rows = list(jobs), b + dummy, c
    d = len(jobs) + len(b) + extra - m
    ca = list(zip(rng.sample(c, len(incoming)), [index[x] for x in incoming]))
    edges.update((jobs[j][0], z) for z, j in ca)
    dc = len(b) + len(c) - m
    bc = list(zip(rng.sample(b, dc) + dummy, rng.sample(c, dc + extra)))
    edges.update((y, z) for y, z in bc if y in b)

    # Fill outgoing links in the order of the proof, saving the adjacent
    # jobs or advances for last.
    ab = []
    used = set()
    for j, (x, y) in jobs.items():
        if j == -1 or x in incoming or len(ab) == d:
            continue
        if x is None:
            z = next(t for t in b if t not in used and t != y)
        elif y is not None and (x, y) in edges:
            z = next(t for t in b[4 + count:mu] if t not in used and t != y)
        else:
            z = b[x if mode == 1 else len(right) + x]
            assert (x, z) in edges
        assert z not in used and z != y
        used.add(z)
        ab.append((j, z))
    assert len(ab) == d
    rounds = arrange(rows, ca + ab + bc, m)
    assert rounds
    check(colors, edges, rounds, jobs, mode, p, stats)
    stats[kind] += 1
    stats['padded'] += bool(dummy)


def main():
    rng = Random(1451)
    stats = Counter()
    for m in range(5, 14):
        direct(make_colors(m, m, 1), m, rng, stats, True)
        for _ in range(200):
            a = rng.randint(1, m)
            b = rng.randint(m + 1 - a, m)
            direct(make_colors(a, b, 2 * m + 1 - a - b), m, rng, stats)
            a = rng.randint(3, m - 1)
            b = rng.randint(m + 2 - a, m - 1)
            mixed(make_colors(a, b, 2 * m + 1 - a - b), m, rng, stats, 'tight')
            b = rng.randint(2, (m + 1) // 2)
            mixed(make_colors(m, b, m + 1 - b), m, rng, stats, 'forced')
    for k in range(3, 9):
        for _ in range(60):
            mixed(make_colors(*([2 * k + 1] * 3)), 3 * k + 1, rng, stats, 'cycles')
    # With h_B=3 all eligible A jobs need outgoing links.
    for k in range(4, 8):
        for _ in range(20):
            mixed(make_colors(k + 4, 2 * k + 1, k + 4), 2 * k + 4, rng, stats, 'cycles')
    assert stats['adjacent with outgoing link']
    print(stats)


if __name__ == '__main__':
    main()
