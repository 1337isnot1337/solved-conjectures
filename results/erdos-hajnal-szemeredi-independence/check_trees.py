"""Finite tests of the two tree arguments. No infinitary assertion is tested."""

from functools import cache
from itertools import product


def check_pseudotrees(n):
    """Enumerate all forests on n named points, including disconnected ones.

    The names also give the enumeration in the quotient argument. A color
    can be tested independently by taking every possible subset of classes.
    """
    forests = colors = needs_bit = 0
    vertices = range(n)
    # A self-parent specifies a root.
    for parents in product(vertices, repeat=n):
        up = []
        for v in vertices:
            path = {v}
            while parents[v] != v and parents[v] not in path:
                v = parents[v]
                path.add(v)
            if parents[v] != v:
                break
            up.append(path)
        if len(up) != n:
            continue
        forests += 1
        below = {(x, y) for y in vertices for x in up[y] if x != y}
        label = [min(y for y in vertices if x in up[y]) for x in vertices]
        labels = set(label)
        quotient = {(label[x], label[y]) for x, y in below if label[x] != label[y]}
        assert all(i < j for i, j in quotient)
        assert all((i, k) in quotient for i, j in quotient for u, k in quotient if j == u)
        assert all((i, j) in quotient or (j, i) in quotient
                   for i, k in quotient for j, l in quotient if k == l and i != j)
        assert all(y in up[x] or x in up[y] for x in vertices for y in vertices
                   if label[x] == label[y])
        forks = [(x, y, z) for x, y in below for t, z in below
                 if x == t and y < z and y not in up[z] and z not in up[y]]
        forbidden = [{i, j, k} for i, j in quotient for u, k in quotient
                     if i == u and j < k and (j, k) not in quotient]
        for mask in range(1 << n):
            chosen = {v for v in vertices if (mask >> v) & 1}
            if not chosen <= labels or any(f <= chosen for f in forbidden):
                continue
            colors += 1
            ones = {x for x, y in below if label[y] in chosen and label[x] != label[y]}
            plain_fails = False
            for fork in forks:
                if all(label[v] in chosen for v in fork):
                    plain_fails = True
                    assert 0 < sum(v in ones for v in fork) < 3
            needs_bit += plain_fails
    assert forests == (n + 1) ** (n - 1)
    return forests, colors, needs_bit


def check_intervals():
    """All induced subgraphs of the full two-step sibling construction."""
    def build(t, height):
        yield t
        if height:
            paths = list(build(t + (0,), height - 1))
            yield from paths
            for j, target in enumerate(paths, 1):
                source = t + (j,)
                yield from build(source, height - 1)
                end[source] = target

    end = {}
    tree = list(build((), 2))
    assert len(tree) == 13

    def prefix(t, q):
        return t == q[:len(t)]

    def adjacent(t, q):
        return t in end and len(q) >= len(t) and prefix(q, end[t])

    # Adjacency uses the interval from the zero sibling to end[t].
    out = [sum(1 << i for i, q in enumerate(tree) if adjacent(t, q)) for t in tree]
    neighbors = [out[i] | sum(1 << j for j, a in enumerate(out) if a >> i & 1)
                 for i in range(len(tree))]
    descendants = [sum(1 << i for i, q in enumerate(tree) if t != q and prefix(t, q))
                   for t in tree]

    @cache
    def alpha(mask):
        if not mask:
            return 0
        i = mask.bit_length() - 1
        rest = mask ^ (1 << i)
        return max(alpha(rest), 1 + alpha(rest & ~neighbors[i]))

    for mask in range(1, 1 << len(tree)):
        leaves = sum(1 << i for i, more in enumerate(descendants)
                     if mask >> i & 1 and not mask & more)
        sources = sum(bool(mask & a) for i, a in enumerate(out) if mask >> i & 1)
        assert sources < leaves.bit_count()
        assert 2 * alpha(leaves) >= leaves.bit_count()
        assert 3 * alpha(mask) >= mask.bit_count() + 1
    return mask


if __name__ == "__main__":
    print("Labeled forests, allowed single color classes, classes needing the extra bit")
    for n in range(1, 7):
        print(n, check_pseudotrees(n))
    print("Nonempty vertex sets in the two-step construction", check_intervals())
