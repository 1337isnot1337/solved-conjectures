"""Construct simultaneous visits from intervals of a linear extension."""

from collections import Counter
from itertools import combinations

from check_schedule import distances, produce, samples, schedule
from check_tours import reaches, semi_transitive


def cycles(vs, rel):
    # The numeric labels form a linear extension.
    left = set(vs)
    out = []
    while left:
        c = [min(left)]
        left.remove(c[0])
        while True:
            pair = next(((x, i) for x in sorted(left) for i, y in enumerate(c)
                         if (x, y) not in rel and (y, x) not in rel), None)
            if pair is None:
                break
            x, i = pair
            c = c[i:] + c[:i]
            j = next((j for j in range(1, len(c)) if (c[j], x) not in rel), len(c))
            c.insert(j, x)
            left.remove(x)
        assert all((y, x) not in rel for x, y in zip(c, c[1:] + c[:1]))
        out.append(c)
    assert all((x, y) in rel for i, c in enumerate(out)
               for e in out[i+1:] for x in c for y in e)
    return out


def simultaneous(group, d):
    left = set(group)
    order = []
    while left:
        x = next((u for u in sorted(left)
                  if all(d[v][u] >= 2 for v in left if v != u)), None)
        if x is None:
            return None
        order.append(x)
        left.remove(x)
    return order


def arrange(block, group, rel):
    remaining = set(block) - set(group)
    head, tail = [], []
    for c in cycles(remaining, rel):
        # A component can precede the group if it can end outside its up-set.
        last = next((i for i, z in enumerate(c)
                     if all((w, z) not in rel for w in group)), None)
        if last is not None:
            assert not tail
            head.extend(c[last+1:] + c[:last+1])
            continue
        first = next((i for i, z in enumerate(c)
                      if all((z, w) not in rel for w in group)), None)
        if first is None:
            return None
        tail.extend(c[first:] + c[:first])
    return head + group + tail


def best_plan(vs, rel, d):
    # Consider every interval and every possible group in it.
    best = [(0, [])]
    for end in range(1, len(vs)+1):
        score, path = best[-1]
        answer = (score, path + [vs[end-1]])
        for start in range(end-1):
            before, prefix = best[start]
            block = vs[start:end]
            for size in range(len(block), 1, -1):
                if before + size - 1 <= answer[0]:
                    break
                for subset in combinations(block, size):
                    group = simultaneous(subset, d)
                    if group is not None:
                        piece = arrange(block, group, rel)
                        if piece is not None:
                            answer = (before + size - 1, prefix + piece)
                            break
        best.append(answer)
    return best[-1]


def example(r):
    # Each interval has a directed path and a vertex incomparable to it.
    n = 4*r+1
    edges = {(0, 1), (0, 4)}
    for i in range(r):
        a = 4*i+1
        edges.update({(a, a+1), (a+1, a+2)})
        if i:
            edges.update((x, y) for x in (a-2, a-1) for y in (a, a+3))
    rel = reaches(n, edges)
    assert semi_transitive(edges, rel)
    d = distances(n, edges)
    path = []
    for i in range(r):
        a = 4*i+1
        path += arrange(range(a, a+4), [a, a+2], rel)
    assert produce(n, edges, d, path, schedule(path, d)) <= 3*r+1


def check(n):
    out = Counter()
    for edges in samples(n):
        rel = reaches(n, edges)
        if not edges or not semi_transitive(edges, rel):
            continue
        vs = sorted({v for u, v in edges})
        d = distances(n, edges)
        score, order = best_plan(vs, rel, d)
        assert sorted(order) == vs
        k = produce(n, edges, d, order, schedule(order, d))
        bound = len(vs)+1-score
        assert k <= bound
        out['words'] += 1
        out['improved'] += score >= 1
        out['multiple'] += score >= 2
        out['crossing'] += bound <= n//2 < len(vs)+1
    print(n, *(out[c] for c in ('words', 'improved', 'multiple', 'crossing')), flush=True)


if __name__ == '__main__':
    for size in range(2, 10):
        check(size)
    for r in range(1, 6):
        example(r)
