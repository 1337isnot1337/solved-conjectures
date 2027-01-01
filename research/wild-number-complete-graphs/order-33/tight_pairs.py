"""Check the three-colour component claims and the tight-pair recurrence."""

from math import comb


def matchings(vertices):
    if not vertices:
        yield {}
        return
    u = min(vertices)
    for v in vertices - {u}:
        for mate in matchings(vertices - {u, v}):
            yield {**mate, u: v, v: u}


def component(root, *maps):
    seen = {root}
    queue = [root]
    while queue:
        x = queue.pop()
        for mate in maps:
            if mate[x] not in seen:
                seen.add(mate[x])
                queue.append(mate[x])
    return seen


def failures(a, b):
    return {x for x in a if a[b[x]] != b[a[x]]}


def check(n):
    points = set(range(n))
    a = {x: x ^ 1 for x in points}
    b = dict(enumerate([5, 2, 1, 4, 3, 0]))
    b.update({x: 6 + ((x - 6) ^ 2) for x in points - set(b)})
    X = failures(a, b)
    assert X == set(range(6))
    hits = 0
    for c in matchings(points):
        if any(c[x] in (a[x], b[x]) for x in points):
            continue
        Y, Z = failures(a, c), failures(b, c)
        if len(Y) != 6 or len(Z) != 6 or component(0, a, b, c) != points:
            continue
        hits += 1
        assert all(c[x] not in component(x, a, b) for x in points - X)
        for U, V in [(X, Y), (X, Z), (Y, Z)]:
            assert len(U & V) == (18 - n) // 2
        if n == 10:
            path = X & Y & Z
            ends = {x for x in path if a[x] not in path or b[x] not in path}
            assert len(path) == 3 and len(ends) == 2
            assert ends == {x for x in X if c[x] in X}
        if n == 14:
            assert not X & Y & Z
            assert all(c[x] not in X for x in X)
    return hits


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    counts = [check(n) for n in (6, 10, 14)]
    assert counts == [4, 24, 96]
    edges = [comb(9, 2)]
    for n in range(13, 34, 4):
        edges.append(max(n * n // 3, edges[-1] + 2 * n + 8))
    assert edges == [36, 70, 112, 162, 220, 286, 363]
    assert 6 * comb(33, 2) + edges[-1] == 3531
    print("Third matchings on 6, 10, 14 points", counts)
    print("Tight-pair bounds on 9, 13, ..., 33 colours", edges)


if __name__ == "__main__":
    main()
