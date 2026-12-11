"""Exact edge expansion for the bounded witnesses in the research note."""

from fractions import Fraction as Q
from itertools import product
from math import prod


def graph(k, closed, swap=0):
    a = [f"a{i}" for i in range(k)]
    b = [f"b{i}" for i in range(k)]
    edges = set()

    def add(*pools):
        for row in product(*pools):
            edge = frozenset(row)
            assert len(edge) == 4 and edge not in edges
            edges.add(edge)

    for i in range(k):
        add("u", [a[i]], ["c", b[i]], (set(b) - {b[i]}) | set("xy"))
        following = {a[(i + 1) % k]} if closed or i + 1 < k else set()
        add("v", [b[i]], {"c"} | following, (set(a) - following) | set("xy"))
    add("u", "v", "x", "y")

    if swap:
        assert closed and k >= 3
        add("w", a, b, "cxy")
        moving = set("u" if swap == 1 else "uv")
        fixed = set("uvw") - moving
        for i in range(k):
            incoming = {b[i]} if swap == 1 else {b[i], b[i - 1]}
            other = set(b) - incoming
            for s, t in product(moving, other):
                edges.remove(frozenset((a[i], "c", s, t)))
            for s, t in product(fixed, incoming):
                edges.remove(frozenset((a[i], "c", s, t)))
            add([a[i]], "c", fixed, moving)
            add([a[i]], "c", other, incoming)
    return edges


def value(edges, weights):
    assert min(weights.values()) >= 0 and sum(weights.values()) == 4
    return sum(prod(weights.get(i, 0) for i in edge) for edge in edges)


if __name__ == "__main__":
    for size in range(1, 9):
        weights = {f"{p}{i}": Q(1, size) for p in "ab" for i in range(size)}
        weights.update(c=1 - Q(1, size), x=Q(1, 2*size), y=Q(1, 2*size))
        weights.update(u=Q(1, 2), v=Q(1, 2))
        assert value(graph(size, True), weights) == 1 + Q(1, 16*size**2)

    weights.update(u=Q(3, 4), v=Q(1, 4))
    assert value(graph(8, False), weights) == 1 + Q(1, 4096)
    print("Cycles of lengths 2 to 16 and the 16-vertex path checked.")

    first = dict(a1=1, c=1, u=1, v=Q(1, 3), x=Q(1, 3), y=Q(1, 3))
    second = dict.fromkeys(("u", "c", "b1", "b0", "b2"), Q(3, 5))
    second["a1"] = 1
    for size in (3, 4, 9):
        assert value(graph(size, True, 1), first) == Q(28, 27)
        assert value(graph(size, True, 2), second) == Q(27, 25)
    print("Both selector obstructions checked on three cycle sizes.")
