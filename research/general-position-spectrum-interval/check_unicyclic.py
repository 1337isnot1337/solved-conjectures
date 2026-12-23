"""Small exhaustive check of the unicyclic interval argument for issue 878."""

from functools import cache


def check(test, *why):
    if not test:
        raise ValueError(why)


@cache
def trees(n):
    """An unordered rooted tree is the sorted tuple of its branches."""

    def multisets(size, lower):
        if not size:
            yield ()
        for k in range(1, size + 1):
            for t in trees(k):
                if t >= lower:
                    for tail in multisets(size - k, t):
                        yield (t,) + tail

    return tuple(multisets(n - 1, ()))


def necklaces(n, c):
    if c == 0:
        if n == 0:
            yield ()
        return
    for k in range(1, n - c + 2):
        for t in trees(k):
            for rest in necklaces(n - k, c - 1):
                yield (t,) + rest


def cases(n):
    for c in range(3, n + 1):
        for word in necklaces(n, c):
            if word != max(w[i:] + w[:i] for w in (word, word[::-1]) for i in range(c)):
                continue
            # 0 is a cycle vertex with an attachment whenever n > c.
            edges = [(i, (i + 1) % c) for i in range(c)]
            queue = list(word)
            for p, t in enumerate(queue):
                for child in t:
                    edges.append((p, len(queue)))
                    queue.append(child)
            check(len(edges) == n, word)
            yield c, edges


@cache
def subset_masks(n):
    return sorted(range(1 << n), key=int.bit_count, reverse=True)


def gp(edges, orient):
    n = len(edges)
    adj = [[] for _ in range(n)]
    for i, (p, q) in enumerate(edges):
        if orient >> i & 1:
            p, q = q, p
        adj[p].append(q)
    dist = []
    for source in range(n):
        d = [n] * n
        d[source] = 0
        queue = [source]
        for u in queue:
            for v in adj[u]:
                if d[v] == n:
                    d[v] = d[u] + 1
                    queue.append(v)
        dist.append(d)
    bad = set()
    for x in range(n):
        for z in range(n):
            if 2 <= dist[x][z] < n:
                for y in range(n):
                    if y != x and y != z and dist[x][y] + dist[y][z] == dist[x][z]:
                        bad.add((1 << x) | (1 << y) | (1 << z))
    for m in subset_masks(n):
        if all(m & b != b for b in bad):
            return m.bit_count()


def outside(edges, c, arc_from_root):
    # Choose all off-cycle vertices as sources or sinks.
    mask = 0
    source = list(arc_from_root)
    for i in range(c, len(edges)):
        p, q = edges[i]
        if not source[p]:
            mask |= 1 << i
        source.append(not source[p])
    return mask


def verify(c, edges):
    n = len(edges)
    score = [gp(edges, m) for m in range(1 << n)]
    check(set(score) == set(range(min(score), max(score) + 1)), edges)
    if n == c:
        return
    sinks = outside(edges, c, [True] * c)
    for cycle in range(1 << c):
        check(score[cycle | sinks] >= n - c + 1, edges, cycle)
    for old, value in enumerate(score):
        for v in range(c, n):
            to_v = sum(1 << i for i, (x, y) in enumerate(edges) if x == v)
            from_v = sum(1 << i for i, (x, y) in enumerate(edges) if y == v)
            for force in [to_v, from_v]:
                new = (old & ~(to_v | from_v)) | force
                check(score[new] >= value - 1, old, v, force)
    # The chain starts at 0, the shortcut goes from c-1 to c-2.
    special = (1 << (c - 2)) | outside(edges, c, [False] * (c - 1) + [True])
    check(score[special] == n - c + 2, edges, special)
    for t in range(4, c + 1, 2):
        length = c - t + 1
        mask = sum(1 << j for j in range(length, c, 2))
        ends = [not (mask >> j & 1) for j in range(c)]
        check(score[mask | outside(edges, c, ends)] == n - c + t, edges, t)
        ends[0] = False  # Reverse all branches at 0, which also suffices.
        check(score[mask | outside(edges, c, ends)] == n - c + t - 1, edges, t - 1)


if __name__ == "__main__":
    total = oriented = 0
    for n, expected in enumerate([1, 2, 5, 13, 33, 89], start=3):
        count = 0
        for c, edges in cases(n):
            verify(c, edges)
            count += 1
        check(count == expected, n, count)
        total += count
        oriented += count * 2**n
        print(n, count, count * 2**n)
    print(f"Passed {total} graphs, {oriented} orientations.")
