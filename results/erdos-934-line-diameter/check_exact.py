"""Small prime-field checks of the exact lifts and the missing-direction example."""
from itertools import combinations, product

from check import bits, graph, line_check, pairs


def lift(base, q, k):
    """Enumerate the edges above each seed edge, using polynomial coefficients."""
    assert q in (2, 3, 5) and k > 0
    ring = list(product(range(q), repeat=k))
    pts = list(product(ring, repeat=2))
    a = len(ring)
    assert a == q**k
    assignments = {}
    for v, row in enumerate(base):
        labels = list(bits(row))
        assert len(labels) <= q + 1
        if v % 2:
            labels.reverse()
        for i, w in enumerate(labels):
            assignments[v, w] = i

    def chart(pt, slope):
        x, y = pt
        if slope == q:
            return y, x
        return x, tuple((b - slope * c) % q for c, b in zip(x, y))

    def edges():
        for i, j in pairs(base):
            right = {chart(pt, assignments[j, i]): r for r, pt in enumerate(pts)}
            assert len(right) == a * a
            for l, pt in enumerate(pts):
                x, y = chart(pt, assignments[i, j])
                for u in ring:
                    v = tuple((sum(x[r] * u[m-1-r] for r in range(m)) - y[m]) % q
                              for m in range(k))
                    yield i*a*a+l, j*a*a+right[u, v]

    result = graph(len(base) * a * a, edges())
    assert all(row.bit_count() == a * base[v // (a*a)].bit_count()
               for v, row in enumerate(result))
    assert len(pairs(result)) == a**3 * len(pairs(base))
    return result


def bipartite(d):
    return graph(2*d, product(range(d), range(d, 2*d)))


def verify(base, q, k):
    line_check(base, 3)
    result = lift(base, q, k)
    line_check(result, 3)
    print(q, k, len(result), len(pairs(result)), result[0].bit_count())


def missing(q, k):
    # Omit the vertical direction at every vertex of K_{q,q}.
    result = lift(bipartite(q), q, k)
    zero = 0
    # Coefficients use increasing powers.  The vertical vectors have y = ±t^(k-1).
    right = q ** (2*k+1)
    first, second = (zero, right), (1, right+q-1)
    for i, j in (first, second):
        assert result[i] >> j & 1
    for i, j in product(first, second):
        assert i != j and not (result[i] >> j & 1 or result[i] & result[j])
    print("omitted direction, distant pair", q, k, first, second)


if __name__ == "__main__":
    assert __debug__, "assertions required"
    print("q k order size degree")
    for prime, power in [(2, 1), (2, 2), (2, 3), (3, 2), (5, 1)]:
        verify(bipartite(prime + 1), prime, power)
    triples = list(map(frozenset, combinations(range(7), 3)))
    odd = graph(35, ((i, j) for i, j in combinations(range(35), 2)
                     if triples[i].isdisjoint(triples[j])))
    verify(odd, 3, 1)
    for case in [(2, 1), (3, 2), (5, 1)]:
        missing(*case)
