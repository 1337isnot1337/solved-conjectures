"""Finite checks for transport, covers and square ranks. Standard library only."""
from itertools import combinations, product


def triangle_entry(red, level):
    """Order the vertices i,j,k and the edges ij,jk,ki."""
    f, g, h = red
    x, y, z = level
    if len({x - f - h, y - g - f, z - h - g}) != 1:
        return None
    # The off-diagonal entry of L^2+L, with L the red Laplacian.
    return ((1 - x - y) * (-f) + h * g) % 2


def parity():
    possible = {}
    for red, levels in product(product(range(2), repeat=3), repeat=2):
        q = triangle_entry(red, levels)
        if q is None:
            continue
        x, y, z = levels
        f, g, h = red
        assert q == int(f != g == h)
        assert q == 0 or (x == y == f)
        possible.setdefault((x, y, f), set()).add(q)
    assert len(possible) == 8
    # Check both paths on a square, in cyclic order low, low, high, ?.
    # A Q edge followed by a red cross edge would make QL-LQ odd.
    for w in (0, 1):
        p = (0, 0, 1, w)
        c = (0, 1, 0, 1)
        choices = [possible[p[i], p[(i+1) % 4], c[i]] for i in range(4)]
        assert 1 in choices[0]
        for q in product({1}, *choices[1:]):
            sums = [q[0]*c[1]+q[3]*c[2], c[0]*q[1]+c[3]*q[2]]
            assert sums == [1, 0]
    print("Triangle entries and both possibilities for the fourth vertex passed.")


def ranges():
    three = []
    two = []
    for m in range(7):
        for a in range(m+1, 99):
            for n in range(1, 100-a):
                if 2*n > (14-m)*(12-m) + m:
                    continue
                if 121*n > (99-a)*(2*n-77+7*(m+2)):
                    continue
                if (99*(m+1) + n-a) % 14 == 0:
                    three.append((m, a, n))
            b = 99-a
            s = a if m % 2 else b
            if ((99*(m+1)-a) % 14 == 0 and a*b <= 9*s
                    and s <= min((14-m)*a, (m+1)*b)):
                two.append((m, a))
    assert three == [(0, 1, 84)] and not two
    print("Three levels before the sign test:", three)
    print("Two levels:", two)
    star = [set((1, i)) for i in range(2, 8)]
    overlap = [pair for pair in star if pair.isdisjoint({2, 3, 4})]
    assert len(overlap) == 3
    assert all(sum(signs) for signs in product((-1, 1), repeat=len(overlap)))


def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def rook():
    # Positive control. On the 3-by-3 rook graph each coordinate and
    # unordered pair of values determines a separate opposite-edge class.
    v = list(product(range(3), repeat=2))
    classes = list(product(range(2), combinations(range(3), 2)))
    adj = [[int((i == k) != (j == l)) for k, l in v] for i, j in v]
    for mask in product(range(2), repeat=6):
        lap = [[0]*9 for _ in v]
        for i, j in combinations(range(9), 2):
            if not adj[i][j]:
                continue
            axis = int(v[i][1] != v[j][1])
            key = axis, tuple(sorted((v[i][axis], v[j][axis])))
            if mask[classes.index(key)]:
                lap[i][j] = lap[j][i] = -1
                lap[i][i] += 1
                lap[j][j] += 1
        assert multiply(lap, adj) == multiply(adj, lap)
        lap2 = multiply(lap, lap)
        for i, j in combinations(range(9), 2):
            q = (lap2[i][j] + lap[i][j]) % 2
            if not adj[i][j]:
                assert q == 0
            else:
                k, = [t for t in range(9) if adj[i][t] and adj[j][t]]
                assert q == int(lap[i][j] != lap[i][k] == lap[j][k])
    print("All 64 unions of classes on the smaller rook graph passed.")


def directed_control():
    # Product of two directed triangles. Squares are oriented in parallel.
    v = list(product(range(3), repeat=2))
    f = [[int(((c-a) % 3, (d-b) % 3) in [(1, 0), (0, 1)])
          for c, d in v] for a, b in v]
    r = list(zip(*f))

    def add(x, y):
        return [[a+b for a, b in zip(row, other)] for row, other in zip(x, y)]

    def trace(x):
        return sum(row[i] for i, row in enumerate(x))

    a = add(f, r)
    u = multiply(f, r)
    assert u == multiply(r, f)
    a2 = multiply(a, a)
    assert all(a2[i][j] + a[i][j] == 2+2*(i == j)
               for i, j in product(range(9), repeat=2))
    d = [[x-2*(i == j) for j, x in enumerate(row)] for i, row in enumerate(u)]
    f2 = multiply(f, f)
    c = [[int(x == 2) for x in row] for row in f2]
    assert f2 == add(r, add(c, c))
    assert all(sum(row) == 1 for row in c) and all(sum(row) == 2 for row in d)
    for i, j in product(range(9), repeat=2):
        counts = [0]*4
        for p, q in product(range(9), repeat=2):
            if a[i][p]*a[p][q]*a[q][j]:
                counts[3-f[i][p]-f[p][q]-f[q][j]] += 1
        if c[i][j]:
            assert counts == [0, 0, 6, 0]
    assert trace(multiply(f2, f2)) == 0
    lhs = 4*trace(multiply(list(zip(*c)), multiply(f, f2)))
    assert lhs == trace(multiply(a, multiply(d, d))) == 0
    print("Directed rook control passed.")


def walk_ranges():
    valid = []
    for a, b, c in product(range(13), range(7), range(1, 13)):
        d = 14-b-2*c
        if 2*b+c != 12-a or d < 0:
            continue
        if not all(n == 0 or (n % 2 == 0 and n >= 6) for n in (a, d)):
            continue
        valid.append((a, b, c, d))
    assert valid == [(6, 2, 2, 8), (8, 0, 4, 6), (10, 0, 2, 10)]
    assert 4*21*min(x[0] for x in valid) > 42*(26//3)
    print("Walk multiplicities for forward pairs:", valid)


def torus(n):
    return {(i, j): {((i-1) % n, j), ((i+1) % n, j),
                     (i, (j-1) % 3), (i, (j+1) % 3)}
            for i, j in product(range(n), range(3))}


def cover_rules():
    base, cover = torus(3), torus(6)

    def pi(r):
        return r[0] % 3, r[1]

    t = {}
    for r in cover:
        x = pi(r)
        assert {pi(u) for u in cover[r]} == base[x]
        for s in cover[r]:
            y = pi(s)
            z, = base[x] & base[y]
            for u in cover[r]:
                a = pi(u)
                if a == y:
                    b = z
                elif a == z:
                    b = x
                else:
                    b, = (base[y] & base[a]) - {x}
                v, = [w for w in cover[s] if pi(w) == b]
                t[r, s, u] = v
    for (r, s, u), v in t.items():
        assert v in cover[u]
        assert t[s, r, v] == u
        assert t[r, u, s] == v
        assert t[u, v, r] == s
    # Check the unnormalized averaging identity on every point mass.
    for a, r in product(cover, repeat=2):
        for u in cover[r]:
            delta = int(u == a)-int(r == a)
            lhs = delta+int(a in cover[u])-int(a in cover[r])
            rhs = delta+sum(int(t[r, s, u] == a)-int(s == a) for s in cover[r])
            assert lhs == rhs
    # One base triangle closes upstairs, the other direction takes six steps.
    assert (0, 0) in cover[0, 2] and (0, 0) not in cover[2, 0]
    print("Triangle and square rules on the double cover:", len(t), "transfers")


def traces():
    # k = 0 through 4 on the base eigenvalues, compared with the SRG recurrence.
    diag, edge, other = 1, 0, 0
    for k in range(5):
        assert 99*diag == 14**k + 54*3**k + 44*(-4)**k
        diag, edge, other = 14*edge, diag+edge+12*other, 2*edge+12*other
    p = lambda x: (x+4)**2 * (x-14)**2
    assert p(3) > 0 and p(-4) == p(14) == 0
    print("Base spectral traces through degree four passed.")


def parity_lift():
    """Use one common frame for all four triangle reflections."""
    for m in range(2, 8):
        def reflection(a, x):
            # Conjugate a reflection with parameter x by one with parameter a.
            return (2*a-x) % m

        def even(items):
            return all(items.count(x) % 2 == 0 for x in items)

        def lifted(word):
            prefix, decorated = set(), []
            for a in word:
                image = {reflection(a, x) for x in prefix}
                decorated.append((a, frozenset({a} ^ prefix ^ image)))
                prefix ^= {a}
            assert not prefix
            return decorated

        first = second = opposed = 0
        for word in product(range(m), repeat=4):
            if not even(word):
                continue
            first += 1
            a, b, c, d = word
            alternating = a == c and b == d and a != b
            passes = even(lifted(word))
            assert passes == (not alternating or (2*a-2*b) % m == 0)
            if not passes:
                continue
            opposed += int(alternating)
            second += 1
            # All flat assignments of the four edge parameters.
            for x, y, z in product(range(m), repeat=3):
                labels = (x, y, z, (x-y+z) % m)
                offset, sign, displacement = 0, 1, 0
                for edge, common in zip(labels, word):
                    # Prefix s -> sign*s+offset. Recover the local loop.
                    local = sign*(common-2*offset) % m
                    displacement += local-edge
                    offset = (offset+sign*edge) % m
                    sign = -sign
                assert offset == displacement % m == 0
        assert first == 3*m*m-2*m
        assert opposed == (m if m % 2 == 0 else 0)
        assert first-second == m*(m-1)-opposed
        print("Cyclic modulus, first and second passes:", m, first, second)


def hamming_ranks():
    """Direct independent checks on a 27-point graph with distant pairs."""
    vertices = list(product(range(3), repeat=3))

    def adjacent(x, y):
        return sum(a != b for a, b in zip(x, y)) == 1

    def edge(x, y):
        return tuple(sorted((x, y)))

    edges = [edge(x, y) for x, y in combinations(vertices, 2) if adjacent(x, y)]
    triangles = {}
    squares = []
    for x, y in combinations(vertices, 2):
        common = [z for z in vertices if adjacent(x, z) and adjacent(y, z)]
        if adjacent(x, y):
            z, = common
            triangles[edge(x, y)] = tuple(sorted((x, y, z)))
        elif common:
            s, t = common
            if x < min(s, t):
                squares.append([edge(x, s), edge(s, y), edge(y, t), edge(t, x)])
    blocks = sorted(set(triangles.values()))
    assert (len(edges), len(squares), len(blocks)) == (81, 81, 27)

    def rank(rows, p):
        pivots = {}
        for v in rows:
            for i in range(len(v)):
                a = v[i]
                if not a % p:
                    continue
                if i not in pivots:
                    pivots[i] = [x*pow(a, -1, p) % p for x in v]
                    break
                v = [(x-a*y) % p for x, y in zip(v, pivots[i])]
        return len(pivots)

    full, compressed = [], []
    for square in squares:
        r = [0]*len(edges)
        s = [0]*len(blocks)
        for i, e in enumerate(square):
            r[edges.index(e)] += (-1)**i
            s[blocks.index(triangles[e])] += (-1)**i
        full.append(r)
        compressed.append(s)
    for p in (3, 5, 7, 11):
        assert rank(full, p) == 54 and rank(compressed, p) == 26
    assert rank(full, 2) < 54 and rank(compressed, 2) < 26
    print("Hamming graph ranks for odd primes 3 through 11 passed.")


if __name__ == "__main__":
    parity()
    ranges()
    rook()
    walk_ranges()
    directed_control()
    cover_rules()
    traces()
    parity_lift()
    hamming_ranks()
