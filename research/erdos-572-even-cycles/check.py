"""Finite checks of the characteristic-two matrix calculations. Python 3.10+."""

from collections import deque
from itertools import combinations, permutations, product

F = range(8)
NONZERO = range(1, 8)
ZERO = (0, 0, 0, 0)
ID = (1, 0, 0, 1)


def multiply(a, b):
    """Use the polynomial basis for F_2[x]/(x^3+x+1)."""
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        if a & 8:
            a ^= 0b1011
        b >>= 1
    return c


M = [[multiply(a, b) for b in F] for a in F]
SQ = [M[a][a] for a in F]
ROOT = [SQ.index(a) for a in F]
INV = [0] + [M[a].index(1) for a in NONZERO]


def plus(x, y):
    return tuple(a ^ b for a, b in zip(x, y, strict=True))


def times(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (M[a][e] ^ M[b][g], M[a][f] ^ M[b][h],
            M[c][e] ^ M[d][g], M[c][f] ^ M[d][h])


def step(y, b):
    return (M[b][y], b, M[b][SQ[y]], M[b][y])


def expansion(word, precision):
    """Direct polynomial matrix multiplication, keeping degrees 0 to precision."""
    result = [ID] + [ZERO] * precision
    for y, b in word:
        x = step(y, b)
        for degree in range(precision, 0, -1):
            result[degree] = plus(result[degree], times(result[degree-1], x))
    return result


def moments(g):
    a, b, c, _ = g[1]
    _, u, v, _ = g[2]
    return b, ROOT[u ^ M[a][b]], a, ROOT[v ^ M[a][c]], c


def check_pairs():
    count = 0
    for y, z in permutations(F, 2):
        for b, c in product(NONZERO, repeat=2):
            word = [(y, b), (z, c)]
            g = expansion(word * 2, 4)
            scalar = M[M[b][c]][SQ[y ^ z]]
            x, w = step(y, b), step(z, c)
            assert g[1] == ZERO and g[2] == (scalar, 0, 0, scalar)
            assert g[3] == tuple(M[scalar][v] for v in plus(x, w))
            assert g[4][0] ^ g[4][3] == SQ[scalar] != 0
            assert moments(expansion(word, 2)) == plus(
                moments(expansion(word[:1], 2)), moments(expansion(word[1:], 2)))
            count += 1
    print(count, "alternating words, commutators and moment sums checked")


def maps_to(g, y, z):
    a, b, c, d = g
    return c ^ M[d][y] == M[z][a ^ M[b][y]]


def check_four():
    count = 0
    covered = set()
    for ys in permutations(F, 4):
        # Solve the first-coefficient equations by Vandermonde weights.
        weights = []
        for y in ys:
            v = 1
            for z in ys:
                if y != z:
                    v = M[v][y ^ z]
            weights.append(INV[v])
        for scale in NONZERO:
            word = [(y, M[b][scale]) for y, b in zip(ys, weights, strict=True)]
            g = expansion(word, 4)
            assert g[1] == ZERO
            a, b, c, d = g[2]
            assert a == d and SQ[a] ^ M[b][c] != 0
            assert g[4][0] ^ g[4][3] == SQ[a] ^ M[b][c]
            assert all(maps_to(g[2], ys[i], ys[(i+2) % 4]) for i in range(4))
            covered.add(g[2])
            count += 1

    # Independent enumeration of all nonsingular matrices with the pair property.
    expected = set()
    for a, b, c in product(F, repeat=3):
        x = (a, b, c, a)
        if SQ[a] ^ M[b][c]:
            pairs = sum(maps_to(x, y, z) for y, z in combinations(F, 2))
            if pairs >= 2:
                expected.add(x)
    assert expected == covered
    print(count, "four-distinct-direction closed first coefficients,", len(covered),
          "second coefficients with two interchanged pairs")


def pack(v):
    return sum(a << (3*i) for i, a in enumerate(v))


def check_generation():
    # Encode a group element by its five additive coordinates and the upper
    # left entry of its degree-two coefficient. The latter has one cross term.
    universe = 8**6
    seen = bytearray(universe)
    seen[0] = 1
    size = 1
    generators = []
    for y in range(5):
        for b in (1, 2, 4):
            g = expansion([(y, b)], 2)
            x = ROOT[y]
            powers = [b]
            for _ in range(4):
                powers.append(M[powers[-1]][x])
            assert tuple(powers) == moments(g)
            a, _, c, _ = g[1]
            generators.append((pack(powers), [
                (M[i >> 3][a] ^ M[i & 7][c]) << 15 for i in range(64)]))

        if y == 3:
            queue = deque([0])
        elif y == 4:
            queue = deque(i for i, reached in enumerate(seen) if reached)
        else:
            continue
        while queue:
            value = queue.popleft()
            index = ((value >> 3) & 56) | (value & 7)
            for delta, correction in generators:
                nxt = value ^ delta ^ correction[index]
                if not seen[nxt]:
                    seen[nxt] = 1
                    queue.append(nxt)
                    size += 1
        assert size == 8 ** (y+2)
        print(y+1, "directions generate", size, "elements at precision two")


if __name__ == "__main__":
    check_pairs()
    check_four()
    check_generation()
