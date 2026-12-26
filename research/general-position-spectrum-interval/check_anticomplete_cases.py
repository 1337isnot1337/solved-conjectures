"""Independent checks of the separator cases and end-segment arithmetic."""

from collections import Counter

stats = Counter()


def vertices(s):
    while s:
        yield (s & -s).bit_length() - 1
        s &= s - 1


def neighbours(g, s):
    out = 0
    for i in vertices(s):
        out |= g[i]
    return out


def connected(g, s):
    found = s & -s
    while found:
        more = neighbours(g, found) & s & ~found
        if not more:
            break
        found |= more
    return found == s


def bipartite(g, s):
    while s:
        frontier = s & -s
        while frontier:
            nxt = neighbours(g, frontier)
            if nxt & frontier:
                return False
            s ^= frontier
            frontier = nxt & s
    return True


def capacity(g, s):
    best = 0
    m = s
    while m:
        if m.bit_count() > best and bipartite(g, m):
            best = m.bit_count()
        m = (m - 1) & s
    return best


def test(g):
    n = len(g)
    whole = (1 << n) - 1
    stats['ordered graphs'] += 1
    for size in (1, 2):
        for start in range(n - size + 1):
            left = (1 << start) - 1
            removed = ((1 << size) - 1) << start
            right = whole ^ (left | removed)
            if connected(g, left | right):
                continue
            assert left and right and not neighbours(g, left) & right
            if min(left.bit_count(), right.bit_count()) < 3:
                if size == 1:
                    assert g[0].bit_count() == 1 or g[-1].bit_count() == 1
                    stats['leaf cases'] += 1
                continue
            stats['large sides, separator size ' + str(size)] += 1
            a, b = capacity(g, left), capacity(g, right)
            assert a + b <= capacity(g, whole) <= a + b + size
            for t in range(6, a + b + 1):
                i = max(3, t - b)
                j = t - i
                c = next((1 << r) - 1 for r in range(3, start + 1)
                         if capacity(g, (1 << r) - 1) == i)
                d = next(whole ^ ((1 << r) - 1) for r in range(n - 3, start + size - 1, -1)
                         if capacity(g, whole ^ ((1 << r) - 1)) == j)
                assert not neighbours(g, c) & d and capacity(g, c | d) == t
                stats['target splits'] += 1


def grow(g):
    n = len(g)
    if n >= 3:
        test(g)
    if n == 9:
        return
    for s in range(1 << (n - 1), 1 << n):
        if not neighbours(g, s) & s:
            grow([g[i] | ((1 << n) if (s >> i) & 1 else 0) for i in range(n)] + [s])


grow([0])
print(dict(stats))
