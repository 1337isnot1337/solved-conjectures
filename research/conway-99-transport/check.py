"""Finite checks for the opposite-edge theorem. Standard library only."""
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


if __name__ == "__main__":
    parity()
    ranges()
    rook()
