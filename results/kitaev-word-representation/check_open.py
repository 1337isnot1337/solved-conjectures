"""Open-list construction for open.md. Run under Python 3 with assertions."""
from collections import Counter
from itertools import combinations, pairwise, permutations, product
from random import Random

from check_half import verify
from check_tours import reaches, semi_transitive


def test(a, s, t, edges, first, pairs, counts):
    n = len(a) + len(s) + len(t)
    reach = reaches(n, edges)
    if not semi_transitive(edges, reach):
        return
    vertices = range(n)
    adj = [{w for w in vertices if (v, w) in edges or (w, v) in edges} for v in vertices]
    assert set.union(*(adj[u] for u in a)) == s
    d = [[0 if i == j or (i, j) in reach else
          2 if (j, i) in reach and i not in adj[j] else 1 for j in vertices] for i in vertices]
    m = [min(d[i][w] for w in s) for i in vertices]
    counts['shift_two'] += max(m) == 2
    for i, j in product(s | t, repeat=2):
        d[i][j] += m[j] - m[i]
    for u, v in product(a, s | t):
        if v not in adj[u]:
            d[u][v] = int(any(d[v][w] == 0 for w in adj[u]))
            d[v][u] = 2 - d[u][v]
    for u, v in product(vertices, repeat=2):
        assert d[u][v] >= 0 and d[u][v] + d[v][u] == (0 if u == v else 2 - (v in adj[u]))
        assert all(d[u][v] <= d[u][w] + d[w][v] for w in vertices)

    def step(u, v):
        return d[u][v] + int(u in s and v in adj[u])

    def total(seq):
        return sum(step(u, v) for u, v in pairwise(seq))

    def insert(seq, block):
        return min((seq[:i]+x+seq[i:] for i in range(len(seq)+1)
                    for x in permutations(block)), key=total)

    r = total(first + first[:1])
    if 2*r > len(first):
        first = first[::-1]
        r = total(first + first[:1])
    assert 2*r <= len(first)
    i = next(i for i in range(len(first)) if d[first[i-1]][first[i]] > 0)
    seq = first[i:] + first[:i]
    w = next(v for v in sorted(s) if d[seq[-1]][v] == 0)
    seq += (w,)
    for v in sorted(s - {w}):
        seq = insert(seq, (v,))
    assert total(seq) <= len(s)+r-2
    for e in pairs:
        seq = insert(seq, e)
        assert total(seq) <= len(s) + (len(seq)-len(s)+1)//2 - 2
    assert sorted(seq) == sorted(s | t)
    k = 2 + total(seq)
    assert k <= n // 2
    counts['tight'] += k == n // 2
    word = sorted(a)
    row = [int(v in a) for v in vertices]

    def visit(goal, full=False):
        assert all(x <= y for x, y in zip(row, goal))
        while row != goal:
            need = {v for v in vertices if row[v] < goal[v]}
            v = next(v for v in sorted(need)
                     if not (full and v in a and need & t)
                     and all(v == w or row[v]-row[w] < d[w][v] for w in vertices))
            row[v] += 1
            word.append(v)

    level = 0
    for i, u in enumerate(seq):
        if i:
            level += step(seq[i-1], u)
        visit([level + x for x in d[u]])
        if u in s:
            visit([level + 2 - d[v][u] for v in vertices], True)
    visit([k]*n)
    word[:len(a)] = sorted(a, key=lambda v: word[::-1].index(v))
    verify(word, n, k, edges)
    counts['words'] += 1


if __name__ == '__main__':
    rng = Random(15991451)
    counts = Counter()
    for ns, nt in product(range(2, 6), range(2, 10)):
        a = set(range(ns+1))
        rest = list(range(len(a), len(a)+ns+nt))
        for _ in range(45):
            rng.shuffle(rest)
            s = set(rest[:ns])
            t = set(rest[ns:])
            u = rest[ns:]
            size = 2 if nt % 2 == 0 else 3
            first = tuple(u[:size])
            pairs = list(zip(u[size::2], u[size+1::2]))
            edges = {(v, w) for v in a for w in s if rng.random() < .42}
            edges.update((v, rng.choice(sorted(s))) for v in a)
            edges.update((rng.choice(sorted(a)), w) for w in s)
            edges.update(tuple(sorted(e)) for e in pairs + list(combinations(first, 2)))
            edges.update(tuple(sorted(e)) for e in combinations(rest, 2) if rng.random() < .11)
            test(a, s, t, edges, first, pairs, counts)
    print(counts)
