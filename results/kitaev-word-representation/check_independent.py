"""Direct checks of the independent-set construction in independent.md."""

from collections import Counter
from itertools import combinations, islice, permutations

from check_half import verify
from check_schedule import samples
from check_tours import reaches, semi_transitive


def check(n, edges, c, ne, x, stats):
    vs = range(n)
    s = sorted(set().union(*(ne[v] for v in x)))
    t = sorted(set(vs) - x - set(s))
    p = [row[:] for row in c]
    for i in s + t:
        for v in x:
            p[i][v] = min(c[i][j] + c[j][v] for j in ne[v])
    m = {i: [p[i][v] + (v in ne[i]) + 2*(v == i) for v in vs] for i in s}
    profile = {v: [r[v] for r in [p[i] for i in s + t] + list(m.values())]
               for v in x}
    disjoint = False
    for a, b in combinations(x, 2):
        if ne[a].isdisjoint(ne[b]):
            disjoint = True
            d = [u-v for u, v in zip(profile[a], profile[b])]
            if max(d) - min(d) < 2:
                return

    def steps(order):
        return zip(order, order[1:] + order[:1])

    def full(order):
        return sum(2-c[j][i] for i, j in steps(order))

    # Try the numerical extension and some other cyclic orders.
    s = list(min(islice(permutations(s), 12), key=full))
    r = 1 if len(t) == 1 else sum(c[i][j] for i, j in steps(t))
    k = full(s)
    if t:
        rows = []
        for i, j in steps(s):
            for z, y in steps(t):
                saved = c[y][i] + c[z][y] + (z == y) - c[z][j] - c[j][i]
                rows.append((saved, i, y))
        saved, i, y = max(rows)
        k += r - saved
        s = s[s.index(i)+1:] + s[:s.index(i)+1]
        t = t[t.index(y):] + t[:t.index(y)]
    assert 2 <= k <= len(s) + r + (full(s) > len(s))
    if any(max(p[i]) > 2 for i in s + t):
        stats['three'] += 1
    if disjoint:
        stats['disjoint'] += 1
    if any(c[a][b] == 0 or c[b][a] == 0 for a, b in combinations(x, 2)):
        stats['comparable'] += 1
    if t:
        stats['inserted'] += 1
    if k <= n//2:
        stats['half'] += 1

    start = p[s[0]][:]
    h = start[:]
    word = []

    def legal():
        return all(0 <= h[a]-h[b] <= 1 for a, b in edges)

    def go(row, level):
        end = [v+level for v in row]
        assert all(a <= b for a, b in zip(h, end))
        while h != end:
            for v in vs:
                if h[v] < end[v]:
                    h[v] += 1
                    if legal():
                        word.append(v)
                        break
                    h[v] -= 1
            else:
                raise AssertionError("No legal move")

    assert legal()
    level = 0
    length = len(profile[next(iter(x))])
    for i, j in steps(s):
        go(p[i], level)
        h[i] += 1
        word.append(i)
        assert legal()
        # The sum of the normalized coordinates respects strict dominance.
        order = sorted(x & ne[i], key=lambda v: (sum(profile[v])-length*p[i][v], v))
        requirements = {(a, b) for a in ne[i] & set(t) for b in order}
        requirements.update(combinations(order, 2))
        todo = ne[i].copy()
        while todo:
            for v in sorted(todo):
                if not any(b == v and a in todo for a, b in requirements):
                    h[v] += 1
                    if legal():
                        word.append(v)
                        todo.remove(v)
                        break
                    h[v] -= 1
            else:
                raise AssertionError("No neighbor order")
        h[i] += 1
        word.append(i)
        assert legal() and h == [v+level for v in m[i]]
        if j != s[0]:
            level += 2-c[j][i]
    if t:
        level += 2-c[t[0]][s[-1]]
        for i, j in steps(t):
            go(p[i], level)
            level += c[i][j]
    go(start, k)

    # Replace all copies of each twin class by copies of one representative.
    for a in sorted(x):
        twins = sorted(v for v in x if ne[v] == ne[a])
        if len(twins) > 1 and twins[0] == a:
            stats['twin classes'] += 1
            first = word.index(a)
            word = [v for j, u in enumerate(word)
                    for v in ((twins if j == first else twins[::-1])
                              if u == a else ([] if u in twins else [u]))]
    verify(word, n, k, edges)
    stats['words'] += 1


def run(n):
    stats = Counter()
    vs = range(n)
    for edges in islice(samples(n), None if n <= 5 else 160):
        rel = reaches(n, edges)
        if not edges or not semi_transitive(edges, rel):
            continue
        ne = [set() for i in vs]
        for a, b in edges:
            ne[a].add(b)
            ne[b].add(a)
        c = [[0 if i == j or (i, j) in rel else
              2 if (j, i) in rel and (j, i) not in edges else 1
              for j in vs] for i in vs]
        candidates = [i for i in vs if ne[i]]
        for size in range(2, len(candidates)):
            for group in combinations(candidates, size):
                x = set(group)
                if all(ne[v].isdisjoint(x) for v in x):
                    check(n, edges, c, ne, x, stats)
    print(n, stats, flush=True)


if __name__ == '__main__':
    for n in range(3, 10):
        run(n)
