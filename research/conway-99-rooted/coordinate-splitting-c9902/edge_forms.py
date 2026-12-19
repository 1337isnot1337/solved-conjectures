"""Check the local operators on every pair of matched wings at seven."""


def partitions(n, maximum=6):
    if not n:
        yield ()
    for i in range(min(n, maximum), 0, -1):
        for tail in partitions(n-i, i):
            yield (i,) + tail


def smith(a):
    """Counts of factors at valuations zero, one and two, by unit pivots."""
    counts = []
    for mod in (343, 49, 7):
        dimension = len(a)
        while any(x % 7 for row in a for x in row):
            i, j = next((i, j) for i, row in enumerate(a) for j, x in enumerate(row)
                        if x % 7)
            inv = pow(a[i][j], -1, mod)
            a = [[(x-row[j]*inv*a[i][l]) % mod for l, x in enumerate(row) if l != j]
                 for k, row in enumerate(a) if k != i]
        counts.append(dimension - len(a))
        a = [[x//7 for x in row] for row in a]
    assert not a
    return counts


def check(cycles):
    pi = []
    planes = []
    for m in cycles:
        start = len(pi)
        pi += [start + (j + (1 if j % 2 else -1)) % (2*m) for j in range(2*m)]
        if m % 2 == 0:
            pair = [[0]*12 for _ in range(2)]
            for j in range(2*m):
                pair[j % 2][start+j] = (-1)**(j//2)
            planes.append((m, pair))

    def restrict(diagonal, p, t, denominator):
        # Coordinates on the basis e_j - e_11.
        def entry(i, j):
            return diagonal*(i == j) + p*(pi[i] == j) + t*((i ^ 1) == j)
        return [[(entry(i, j)-entry(i, 11))*pow(denominator, -1, 343) % 343
                 for j in range(11)] for i in range(11)]

    whole = restrict(109, 0, -1, 120)
    minus = restrict(21, -8, -1, 8)
    plus = restrict(56, 15, 1, 15)
    assert all((u+v-7*w) % 343 == 0 for a, b, c in zip(minus, plus, whole)
               for u, v, w in zip(a, b, c))
    d = 2*len(planes)
    assert smith(whole) == [11, 0, 0]
    assert smith(minus) == smith(plus) == [11-d, d, 0]
    gram = [a+b for a, b in zip(whole, minus)] + [b+[7*x for x in b] for b in minus]
    assert smith(gram) == [22-d, 0, d]

    for matrix, block in [(minus, [[3, 1], [1, 3]]), (plus, [[1, -2], [-2, 1]])]:
        for m, pair in planes:
            for j, v in enumerate(pair):
                values = [sum(x*y for x, y in zip(row, v)) % 49 for row in matrix]
                values.append(-sum(values) % 49)
                assert all(x % 7 == 0 for x in values)
                for n, other in planes:
                    for i, w in enumerate(other):
                        actual = sum(x*y for x, y in zip(values, w))//7
                        expected = m*block[i][j] if pair == other else 0
                        assert (actual-expected) % 7 == 0
    print(cycles, "valuation-two factors in edge kernel", d)


if __name__ == "__main__":
    for partition in partitions(6):
        check(partition)
