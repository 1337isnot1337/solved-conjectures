"""Integer and rational checks of the fixed-size folding calculation."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import prod


def torus(m, n):
    return {i: {i // n * n + (i + j) % n for j in (1, -1)}
            | {(i + n * j) % (m * n) for j in (1, -1)}
            for i in range(m * n)}


def independent(rest, adj, size=None):
    if not rest or size == 0:
        if not size:
            yield set()
        return
    if size is not None and size > len(rest):
        return
    v = min(rest)
    yield from independent(rest - {v}, adj, size)
    for other in independent(rest - {v} - adj[v], adj, None if size is None else size - 1):
        yield other | {v}


def free(s, adj):
    return set(adj) - s - set().union(*(adj[v] for v in s))


def cosh_multiple(k):
    # exp(h) = 2
    return (F(2)**k + F(1, 2)**k) / 2


def fold_check(axis):
    adj = torus(4, 4)
    even = {v for v in adj if sum(divmod(v, 4)) % 2 == 0}
    assert all(axis[axis[v]] == v and adj[axis[v]] == {axis[x] for x in adj[v]} for v in adj)
    assert {axis[v] for v in even} == set(adj) - even
    graph = {v: {axis[w] for w in adj[v]} for v in even}
    data = defaultdict(Counter)
    for s in independent(set(adj), adj):
        a, b = s & even, {axis[v] for v in s - even}
        obs = data[frozenset(a | b), frozenset(a & b)]
        sites = free(s, adj)
        weight = F(2)**(len(a) - len(b))
        obs['count'] += 1
        obs['weight'] += weight
        obs['free'] += len(sites)
        obs['insertion'] += weight * (2 * len(sites & even) + F(len(sites - even), 2))

    totals = defaultdict(Counter)
    for (occ, both), obs in data.items():
        k = len(occ) + len(both)
        singles = occ - both
        labels = {}
        while singles:
            part = {min(singles)}
            while new := (set.union(*(graph[i] for i in part)) & singles) - part:
                part |= new
            for v in part:
                labels[v] = min(part)
            singles -= part
        tilt = prod(cosh_multiple(size) for size in Counter(labels.values()).values())
        u = F(0)
        for v in even - both:
            if graph[v] & both:
                continue
            if v in occ:
                u += int(not graph[v] & occ)
            else:
                q = len({labels[w] for w in graph[v] & occ})
                u += F(2, 2**q)
        assert obs['count'] == 2**len(set(labels.values()))
        assert tilt * obs['count'] == obs['weight']
        assert u * obs['count'] == obs['free']
        assert obs['insertion'] * cosh_multiple(1) >= u * obs['weight']
        totals[k].update(obs)
    for k in range(8):
        assert totals[k]['insertion'] == (k + 1) * totals[k + 1]['weight']
        assert totals[k]['free'] == (k + 1) * totals[k + 1]['count']
    return len(data)


def extension_test():
    adj = torus(4, 6)
    counts, extensions = Counter(), Counter()
    for s in independent(set(adj), adj, 7):
        diff = abs(sum((-1)**sum(divmod(v, 6)) for v in s))
        counts[diff] += 1
        extensions[diff] += len(free(s, adj))
    assert (counts[1], extensions[1]) == (336, 480)
    assert (counts[3], extensions[3]) == (384, 504)
    assert F(extensions[3], counts[3]) < F(extensions[1], counts[1])
    print("Size 7 on 4 by 6: mean insertions fall from 10/7 to 21/16.")


if __name__ == "__main__":
    for name, axis in [
        ('half turn', {i: ((1 - i // 4) % 4) * 4 + (-i) % 4 for i in range(16)}),
        ('reflection', {i: ((1 - i // 4) % 4) * 4 + i % 4 for i in range(16)})]:
        print(name, fold_check(axis), "orbit count patterns")
    extension_test()
