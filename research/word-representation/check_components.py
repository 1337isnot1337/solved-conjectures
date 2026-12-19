"""Check the tree contraction and lifted partitions in components.md."""
from collections import Counter
from itertools import combinations, pairwise, permutations, product
from random import Random

from check_fractional import cost
from check_tours import reaches, semi_transitive


def admissible(c, xs):
    root = xs[0]
    t = {x: c[root][x]-1 if x != root else 0 for x in xs}
    return all(c[x][y] == 1+t[y]-t[x] for x, y in permutations(xs, 2))


def test(parts, edges, counts):
    n = sum(map(len, parts))
    reach = reaches(n, edges)
    if not semi_transitive(edges, reach):
        return
    counts['graphs'] += 1
    adj = [{y for y in range(n) if (x, y) in edges or (y, x) in edges}
           for x in range(n)]
    c = [[0 if i == j or (i, j) in reach else
          2 if (j, i) in reach and j not in adj[i] else 1 for j in range(n)]
         for i in range(n)]
    xs = [p[::2] for p in parts]
    tours, free, t = [], [], {}

    def path(i, x, y):
        p = parts[i]
        a, b = p.index(x), p.index(y)
        return p[a:b+1] if a <= b else p[b:a+1][::-1]

    def used(i, segment):
        p = parts[i]
        lo, hi = sorted((p.index(segment[0]), p.index(segment[-1])))
        tours.extend((p[k], p[k+1]) for k in (*range(0, lo, 2), *range(hi+1, len(p), 2)))

    for i, p in enumerate(parts):
        assert set.union(*(adj[x] for x in xs[i])) == set(p[1::2])
        t[p[0]] = 0
        for a, b, d in zip(xs[i], p[1::2], xs[i][1:]):
            t[d] = t[a]+c[a][b]+c[b][d]-1
        success = next((seg for x, y in permutations(xs[i], 2)
                        if cost(c, seg := path(i, x, y)) <= len(seg)//2), None)
        if success:
            counts['successful_paths'] += 1
            tours.append(success)
            used(i, success)
        else:
            assert all(t[x]+c[x][y]-t[y] == 1 for x, y in permutations(xs[i], 2))
            counts['nonconstant'] += len({t[x] for x in xs[i]}) > 1
            free.append(i)

    chosen, single = [], []
    if free:
        spare = free.pop()
        links = {(i, j): min((t[x]+c[x][y]-t[y], x, y) for x, y in product(xs[i], xs[j]))
                 for i, j in permutations(free, 2)}

        def contract(indices):
            seq = ()
            for k, i in enumerate(indices):
                seg = path(i, links[indices[k-1], i][2],
                           links[i, indices[(k+1) % len(indices)]][1])
                used(i, seg)
                seq += seg
                free.remove(i)
            assert cost(c, seq) == (len(seq)-len(indices))//2 + sum(
                links[i, j][0] for i, j in pairwise(indices+indices[:1]))
            tours.append(seq)

        while pair := next(((i, j) for i, j in combinations(free, 2)
                            if links[i, j][0]+links[j, i][0] <= 1), None):
            contract(pair)
            counts['paired'] += 1
        assert all(t[x]+c[x][y]-t[y] == c[xs[i][0]][xs[j][0]]
                   for i, j in permutations(free, 2) for x, y in product(xs[i], xs[j]))

        def cheap():
            for k in range(len(free), 2, -1):
                for cycle in permutations(free, k):
                    if cost(c, tuple(xs[i][0] for i in cycle)) <= k//2:
                        return cycle

        while cycle := cheap():
            contract(cycle)
            counts['cycle', len(cycle)] += 1

        if free:
            reps = tuple(xs[i][0] for i in free)
            q = min(sum(1 if x == y else c[x][y] for x, y in zip(reps, shifted))
                    for shifted in permutations(reps))
            assert 2*q > len(free)
            chosen = next(group for group in combinations(free, q)
                          if admissible(c, [xs[i][0] for i in group]))
            counts['omit_many'] += q > 1
            for i in [spare] + [j for j in free if j not in chosen]:
                single.append(xs[i][0])
                used(i, (xs[i][0],))
        else:
            chosen = [spare]
            counts['omit_spare'] += 1

    a = [x for i in chosen for x in xs[i]]
    s = set().union(*(adj[x] for x in a))
    assert not a or admissible(c, a)
    assert sorted(a+list(s)+single+[x for seq in tours for x in seq]) == list(range(n))
    assert all(cost(c, u) <= len(u)//2 for u in tours)
    assert len(a)-len(s) >= len(single)
    counts['odd'] += n % 2
    counts['singletons'] += len(single)


if __name__ == '__main__':
    rng = Random(3171451)
    counts = Counter()
    for m in range(2, 8):
        for _ in range(100):
            parts = [tuple(5*i+j for j in (1, 0, 2, 4, 3)) for i in range(m)]
            edges = {(u, v) for p in parts for x in p[::2]
                     for u, v in ((p[1], x), (x, p[3]))}
            # Each index is replaced by three parallel vertices between labels.
            order = reaches(m, {e for e in combinations(range(m), 2) if rng.random() < .36})
            edges.update((parts[i][3], parts[j][1]) for i, j in order
                         if not any((i, k) in order and (k, j) in order for k in range(m)))
            test(parts, edges, counts)
        for _ in range(150):
            perm = rng.sample(range(5*m), 5*m)
            parts = [tuple(perm[j:j+5]) for j in range(0, len(perm), 5)]
            edges = {tuple(sorted(e)) for p in parts for e in pairwise(p)}
            edges.update(tuple(sorted(e)) for e in combinations(perm[1::5]+perm[3::5], 2)
                         if rng.random() < .12)
            test(parts, edges, counts)
    print(counts)
