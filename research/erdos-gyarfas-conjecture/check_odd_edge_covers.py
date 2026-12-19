"""Author replay of the local nine-cycle cover obstructions. Python 3.12+."""

from itertools import islice


def join(g, x, y, length):
    """Attach a path whose length-1 internal vertices are new."""
    h = [list(a) for a in g]
    h.extend([] for _ in range(length - 1))
    for z in (*range(len(g), len(h)), y):
        assert z != x and z not in h[x] and len(h[z]) < 3 and len(h[x]) < 3
        h[x].append(z)
        h[z].append(x)
        x = z
    return tuple(tuple(a) for a in h)


def ring(k):
    return tuple(((i - 1) % k, (i + 1) % k) for i in range(k))


def sixes(g):
    """One copy of each hexagon, starting with its least vertex."""
    for x, adj in enumerate(g):
        for y in adj:
            if y <= x:
                continue
            work = [(x, y)]
            while work:
                path = work.pop()
                if len(path) == 6:
                    if path[-1] > y and x in g[path[-1]]:
                        yield path
                else:
                    work.extend(path + (u,) for u in g[path[-1]] if u > x and u not in path)


def layers(g, sources, radius):
    reached = set(sources)
    for _ in range(radius):
        reached |= {v for u in reached for v in g[u]}
    return reached


def forbidden_ears(g, x, forbidden):
    """At every other vertex mark ear lengths making a forbidden cycle."""
    limit = min(len(g) - 1, max(forbidden) - 1)
    banned = [0] * len(g)
    masks = [sum(1 << (n - i) for n in forbidden if i < n <= i + 8)
             for i in range(limit + 1)]
    stack = [(x, 0, 1 << x)]
    while stack:
        y, k, seen = stack.pop()
        if k == limit:
            continue
        for z in g[y]:
            mark = 1 << z
            if not mark & seen:
                banned[z] |= masks[k + 1]
                stack.append((z, k + 1, seen | mark))
    for y in g[x]:
        banned[y] |= 2
    return banned


def extensions(g, vertices, forbidden):
    """Find a requirement with few completions. No negative edge tests."""
    available = {v for v, a in enumerate(g) if len(a) == 2}
    cache = {}

    def options(x, y, must_start_new):
        # Alternate simple 8-path from x to adjacent y. New edges occur
        # in ears whose ends are old. A new ear interior is saturated
        # within this particular path, so we never return to it here.
        def walk(h, u, k, visited, unfilled, start=False):
            if not k:
                if u == y:
                    yield h
                return
            if u == y:
                return
            if not start:
                for v in g[u]:
                    if v not in visited:
                        yield from walk(h, v, k - 1, visited | {v}, unfilled)
            if u not in unfilled:
                return
            if h is g:
                if u not in cache:
                    cache[u] = forbidden_ears(g, u, forbidden)
                banned = cache[u]
            else:
                banned = forbidden_ears(h, u, forbidden)
            for v in unfilled - visited:
                for length in ((k,) if v == y else range(1, k)):
                    if not (banned[v] >> length) & 1:
                        h2 = join(h, u, v, length)
                        yield from walk(h2, v, k - length, visited | {v}, unfilled - {u, v})
        yield from walk(g, x, 8, {x}, available, must_start_new)

    def new_edge(v):
        for y in g[v]:
            yield from options(v, y, True)

    def covered(a, b):
        work = [(a, {a})]
        while work:
            u, path = work.pop()
            if len(path) == 8:
                if b in g[u]:
                    return True
            else:
                work.extend((v, path | {v}) for v in g[u] if v != b and v not in path)
        return False

    best = None
    for v in sorted(vertices):
        assert 2 <= len(g[v]) <= 3
        tasks = [options(x, v, False) for x in sorted(g[v])
                 if (x > v or x not in vertices) and not covered(x, v)]
        if v in available:
            tasks.append(new_edge(v))
        for task in tasks:
            candidates = list(islice(task, None if best is None else len(best)))
            if not candidates:
                return []
            if best is None or len(candidates) < len(best):
                best = candidates
    if best is None:
        raise ValueError(f'undealt with extension {g}')
    return best


def check(seed, sources, radius, girth, *, unique=False, off=False):
    forbidden = {4, 8, 16} | set(range(3, girth))
    stack = [seed]
    nodes = leaves = maximum = 0
    while stack:
        g = stack.pop()
        nodes += 1
        maximum = max(maximum, len(g))
        if unique:
            seen = set()
            for c in sixes(g):
                if (off and 0 in c) or seen.intersection(c):
                    break
                seen.update(c)
            else:
                seen = None
            if seen is not None:
                leaves += 1
                continue
        children = extensions(g, layers(g, sources, radius), forbidden)
        stack.extend(children)
        if not children:
            leaves += 1
    return nodes, leaves, maximum


def cases():
    yield 'triangle', check(ring(3), range(3), 2, 3)
    yield 'pentagon', check(ring(5), range(5), 2, 5)
    for i in (1, 3):
        yield f'two-hex-{i}', check(join(ring(6), 0, i, 6 - i), range(6), 1, 6)
    yield 'off-hex', check(ring(9), {0}, 3, 6, unique=True, off=True)
    for lengths in ((1, 1, 4), (1, 2, 3), (2, 2, 2), (1, 1, 1, 2)):
        h = ring(9)
        pos = 0
        for k in lengths:
            h = join(h, pos, pos + k, 6 - k)
            pos += k + 1
        assert pos == 9
        yield str(lengths), check(h, range(9), 0, 6, unique=True)


if __name__ == '__main__':
    for label, result in cases():
        print(label, *result, flush=True)
