"""Small exact checks for RANDOM-LATIN.md. Run with Python 3.12+, assertions on."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial


def boxes(n):
    for i, j in combinations(range(n), 2):
        for a, b in combinations(range(n), 2):
            yield (i*n+a, i*n+b, j*n+a, j*n+b)


def graph(n, support):
    adj = {i: set() for i in support}
    for a, b, c, d in boxes(n):
        if {a, b, c, d} <= support:
            for x, y in ((a, d), (b, c)):
                adj[x].add(y)
                adj[y].add(x)
    # Direct alternative using just the column swap.
    for i, j in combinations(support, 2):
        x, y = divmod(i, n)
        u, v = divmod(j, n)
        clash = x != u and y != v and {x*n+v, u*n+y} <= support
        assert (i in adj[j]) == (j in adj[i]) == clash
    return adj


def next_vertex(pool, adj):
    return max(pool, key=lambda i: (len(adj[i] & pool), -i))


def encode(adj, selected):
    pool = set(adj)
    ranks = []
    survivors = []
    skipped = 0
    while len(ranks) < len(selected):
        v = next_vertex(pool, adj)
        pool.remove(v)
        skipped += 1
        if v in selected:
            pool.difference_update(adj[v])
            ranks.append(skipped)
            survivors.append(len(pool))
            skipped = 0
    for t in range(1, len(ranks)+1):
        assert sum(ranks[t:]) <= survivors[t-1]
    return tuple(ranks)


def decode(adj, ranks):
    pool, result = set(adj), set()
    for r in ranks:
        for _ in range(r):
            v = next_vertex(pool, adj)
            pool.remove(v)
        result.add(v)
        pool.difference_update(adj[v])
    return result


def latin_squares(n):
    for rows in product(permutations(range(n)), repeat=n):
        if all(len(set(col)) == n for col in zip(*rows)):
            yield sum(rows, ())


def row_bound(n, cells):
    # The n!-product may have fractional powers. Compare using an integer
    # upper bound on each factor, or raise both sides to a common power.
    sizes = sorted(Counter(u//n for u in cells).values())
    return [0] * (n-len(sizes)) + sizes


def check_encodings(n):
    count = 0
    for mask in range(1 << (n*n)):
        cells = {i for i in range(n*n) if mask >> i & 1}
        adj = graph(n, cells)
        for k in range(1, min(n, len(cells))+1):
            codes = set()
            for entries in combinations(cells, k):
                if any(j in adj[i] for i, j in combinations(entries, 2)):
                    continue
                code = encode(adj, entries)
                assert code not in codes and sum(code) <= len(cells)
                assert decode(adj, code) == set(entries)
                codes.add(code)
                count += 1
    return count


def check_latin(n):
    squares = list(latin_squares(n))
    assert len(squares) == (1, 2, 12)[n-1]
    assert len(squares) * n**(n*n) >= factorial(n)**(2*n)
    # Compare the actual number of completions of every attainable partial
    # prescription with the permanent upper product, avoiding all rounding.
    exponent = factorial(n)
    configurations = 0
    selections = 0
    for mask in range(1 << (n*n)):
        cells = tuple(i for i in range(n*n) if mask >> i & 1)
        fixed = Counter(tuple(square[u] for u in cells) for square in squares)
        sizes = row_bound(n, cells)
        product_bound = 1
        cost = Fraction(1)
        for i, b in enumerate(sizes, 1):
            product_bound *= factorial(i)**((n-b)*exponent//i)
            cost *= Fraction(1, i**b)
        assert cost**n <= Fraction(1, factorial(n)**len(cells))
        assert max(fixed.values())**exponent <= product_bound
        configurations += len(fixed)
        adj = graph(n, set(cells))
        for sq in squares:
            bad = sum({a, b, c, d} <= adj.keys() and
                      len({sq[u] for u in (a, b, c, d)}) < 4
                      for a, b, c, d in boxes(n))
            repeats = sum(sq[i] == sq[j] for i in cells for j in adj[i] if i < j)
            assert bad <= repeats <= 2*bad
            selections += 1
    return configurations, selections


def check_overlap(n):
    # For order four enumerate the first-row-normalized squares. Symbol
    # permutations preserve the hypergraph.
    rows = list(permutations(range(n)))
    seen = 0
    for tail in product(rows, repeat=n-1):
        square = (rows[0],) + tail
        if not all(len(set(col)) == n for col in zip(*square)):
            continue
        word = sum(square, ())
        bad = [q for q in boxes(n) if len({word[i] for i in q}) < 4]
        pairs = Counter(pair for q in bad for pair in combinations(q, 2))
        assert max(pairs.values(), default=0) <= 2
        assert all(len(set(q) | set(t)) >= 6 for q, t in combinations(bad, 2))
        assert len(bad) <= n*n*(n-1)//2
        seen += 1
    assert seen == 24
    return seen


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("This check requires assertions.")
    for order in (1, 2, 3):
        encoded = check_encodings(order)
        partial, tested = check_latin(order)
        print(f"n={order}: {encoded} encodings, {partial} prescriptions, "
              f"{tested} square/support pairs")
    print(f"n=4: {check_overlap(4)} normalized squares, overlap checks passed")
