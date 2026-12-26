"""Independent small checks for the degree-five coefficient gap. Standard library only."""

from fractions import Fraction as Q
from math import comb


def parameters():
    p = Q(2, 5)
    for a, slack in [(Q(6, 5), Q(185593, 48828125)), (Q(9, 7), Q(7730998, 367653125))]:
        assert a - 1 - a**5 * p**4 * (5 - 4*a*p) == slack > 0
    assert 9**9 <= 7**7 * 2**9 and 2 * 3**2 <= 5**2
    total = 0
    for n in range(1, 241):
        for k in range(7, (2*n)//5 + 1):
            l = (6*k + 4)//5
            loss = n * (comb(n-6, l-6) + 5 * comb(n-6, l-5))
            r = Q(5*k, 2*n)**3
            assert loss <= comb(n, l) * r * (l-k)
            assert 5 * comb(l, k) <= 3 * 2**k
            c = 2*n - 3*k + 1
            assert comb(n-k, k) * (c+2*k)**k <= comb(n, k) * c**k
            assert k * Q(2*k, c) >= (k - Q(1, 2)) * r
            total += 1
    return total


def vertices(mask):
    while mask:
        v = mask & -mask
        yield v.bit_length() - 1
        mask ^= v


def counts(adj):
    """Try every legal first force and compute fort containment independently."""
    n = len(adj)
    size = 1 << n
    full = size - 1
    forcing = [False] * size
    forcing[full] = True
    contains_fort = [False] * size
    failed = [0] * (n+1)
    for white in range(1, size):
        blue = full ^ white
        moves = [adj[v] & white for v in vertices(blue)]
        moves = [bit for bit in moves if bit.bit_count() == 1]
        forcing[blue] = any(forcing[blue | bit] for bit in moves)
        # Check the fort definition directly, without using the move list.
        is_fort = all((adj[i] & white).bit_count() != 1
                      for i in range(n) if not white & (1 << i))
        contains_fort[white] = is_fort or any(
            contains_fort[white ^ (1 << v)] for v in vertices(white)
        )
        assert forcing[blue] != contains_fort[white]
        failed[blue.bit_count()] += int(not forcing[blue])
    return failed


def graph(n, edges):
    adj = [0] * n
    for i, j in edges:
        assert 0 <= i < j < n
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return adj


def complements(n, max_degree):
    """A graph of maximum degree at most two is a union of paths and cycles."""
    parts = [(1, False)]
    if max_degree >= 1:
        parts.append((2, False))
    if max_degree >= 2:
        parts.extend((k, cycle) for k in range(3, n+1) for cycle in [False, True])

    def visit(start, first, missing):
        if start == n:
            yield graph(n, ((i, j) for i in range(n) for j in range(i+1, n)
                            if (i, j) not in missing))
            return
        for index in range(first, len(parts)):
            k, cycle = parts[index]
            if start + k > n:
                break
            edges = {(i-1, i) for i in range(start+1, start+k)}
            if cycle:
                edges.add((start, start+k-1))
            yield from visit(start+k, index, missing | edges)

    yield from visit(0, 0, set())


def check_graph(adj):
    n = len(adj)
    assert min(row.bit_count() for row in adj) >= 5
    for k, count in enumerate(counts(adj)):
        assert count >= comb(n-k, k)


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    print(f"Checked {parameters()} finite sample and path inequalities.")
    for n in range(1, 15):
        path = graph(n, ((v, v+1) for v in range(n-1)))
        assert counts(path) == [comb(n-k-1, k) if 2*k < n else 0 for k in range(n+1)]
    num = 0
    for n in range(6, 9):
        for adj in complements(n, n-6):
            check_graph(adj)
            num += 1
    # Irregular, disconnected and almost disconnected examples.
    check_graph(graph(13, ((i, j) for i in range(5) for j in range(5, 13))))
    for bridge in [False, True]:
        check_graph(graph(12, ((i, j) for i in range(12) for j in range(i+1, 12)
                               if i//6 == j//6 or (bridge and (i, j) == (5, 6)))))
    print(f"Checked 14 paths, {num} graphs of orders 6–8 and three larger examples.")


if __name__ == "__main__":
    main()
