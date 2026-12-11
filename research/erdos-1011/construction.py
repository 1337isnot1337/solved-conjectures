"""Verify the 46-vertex lower-bound graph without an external solver."""
from classify import bits, extend, groetzsch


def construction():
    h = groetzsch()
    both = tuple((1 << 11) | row for row in h) + (0,)
    left = both + tuple(h[i] for i in range(11) if i not in (5, 7))
    right = both + ((1 << 5) | (1 << 7),)
    g = extend(h, 0)
    for x in left:
        g = extend(g, x)
    for y in right:
        cross = sum(1 << (12+i) for i, x in enumerate(left) if not x & y)
        g = extend(g, y | cross)

    for i, row in enumerate(g):
        for j in bits(row):
            if i == j or not g[j] >> i & 1 or row & g[j]:
                raise AssertionError((i, j))
    edges = sum(v.bit_count() for v in g)//2
    print(f"{len(g)} vertices, {edges} edges, part sizes {len(left)}, {len(right)}")
    if (len(g), edges, len(left), len(right)) != (46, 237, 21, 13):
        raise AssertionError("Unexpected construction")
    return g


def colorable(g, k):
    calls = 0

    def check(todo, available, used):
        nonlocal calls
        calls += 1
        if not todo:
            return True
        # Minimize remaining color count, then maximize uncolored degree.
        best = (k+1, 0)
        for i in bits(todo):
            if not available[i]:
                return False
            score = available[i].bit_count(), -(g[i] & todo).bit_count()
            if score < best:
                best, v = score, i
        # Unused colors are interchangeable. Try at most the first new one.
        choices = available[v] & ((1 << (used+1))-1)
        for j in bits(choices):
            a = available.copy()
            for w in bits(g[v] & todo):
                a[w] &= ~(1 << j)
            if check(todo ^ (1 << v), a, max(used, j+1)):
                return True
        return False

    result = check((1 << len(g))-1, [(1 << k)-1]*len(g), 0)
    print(f"{k}-colorable = {result} ({calls} recursive calls)")
    return result


if __name__ == "__main__":
    graph = construction()
    if colorable(graph, 5) or not colorable(graph, 6):
        raise AssertionError("Expected chromatic number six")
