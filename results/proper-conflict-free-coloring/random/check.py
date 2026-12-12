"""Finite checks for four colors on random quartic graphs. Standard library only."""
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial, prod


def entropy():
    # Lower polynomial in (7) of ENTROPY.md, in ascending powers of t.
    a = F(5, 3)
    assert a / 12 == F(5, 36)
    poly = [F(2, i * (i - 1)) - a**i / factorial(i) for i in range(2, 11)]
    poly[0] += F(5, 6)
    poly[8] -= a**11 / factorial(11) / (1 - a / 12)
    for j, bound in enumerate([F(3, 10), F(9, 50), F(1, 20), F(1, 2000)]):
        # Substitute t=(j+u)/4, then convert powers of u to degree-8 Bernstein.
        b = [sum(poly[i] * comb(i, l) * j**(i-l) / 4**i
                 for i in range(l, 9)) for l in range(9)]
        coeff = [sum(b[l] * F(comb(k, l), comb(8, l)) for l in range(k+1))
                 for k in range(9)]
        assert min(coeff) > bound
        print(f"interval {j}: minimum Bernstein coefficient {min(coeff)} > {bound}")

    assert 2 * sum(F(2, 3)**i / i for i in range(1, 10, 2)) > F(8, 5)
    v = F(8, 3) - F(32, 3)**2 / (4 * 8 * 6)
    u = (1 + F(1, 9))**2 + 2 * F(1, 9)**2
    assert (v, u, (4*u + 3*v)/16) == (F(56, 27), F(34, 27), F(19, 27))
    loss = u / F(20, 27)**2 / F(15, 4)
    edge = 1 - F(16, 9) / F(32, 5)
    assert (loss, edge) == (F(153, 250), F(13, 18))
    assert (4 - loss - 2) * edge == F(4511, 4500) > 1


def legal(word):
    return any(word.count(i) == 1 for i in word)


def states():
    assert sum(map(legal, product(range(2), repeat=4))) == 8
    words = []
    for w in product(range(3), repeat=4):
        parity = sum(prod(1 if i == x else -1 for x in w) for i in range(3))
        assert 4 * legal(w) == 3 - parity
        if legal(w):
            words.append(w)
    assert len(words) == 60
    assert sum(w.count(x) == 3 for w in words for x in range(3)) == 24
    for k, m, g, rate in [(3, 2, 8, F(2, 3)), (4, 3, 60, F(5, 3)),
                           (16, 9, 60**2, F(5, 3)**2)]:
        assert F(k*g, (k*m)**2) == rate

    # Build 20 W from the ordered legal words instead of the spectral formula.
    pairs = list(permutations(range(4), 2))
    matrix = []
    for a, b in pairs:
        letters = sorted(set(range(4)) - {b})
        next_colors = [letters[w[1]] for w in words if letters[w[0]] == a]
        assert len(next_colors) == 20
        assert next_colors.count(a) == 6
        assert all(next_colors.count(c) == 7 for c in letters if c != a)
        matrix.append([next_colors.count(d) if c == b else 0 for c, d in pairs])
    return matrix


def traces(matrix):
    # The two roots of x^2+7x+20 each have multiplicity three.
    # The remaining nonconstant spaces have symmetric dimension 2 and skew 3.
    power = matrix
    prev, curr = 2, -7
    for j in range(1, 13):
        trace = sum(power[i][i] for i in range(12))
        assert trace == 20**j + 3*curr + 2*(-1)**j + 3
        if j <= 2:
            assert F(trace, 20**j) == [0, F(27, 25)][j-1]
        prev, curr = curr, -7*curr - 20*prev
        power = [[sum(a*b for a, b in zip(row, col)) for col in zip(*matrix)]
                 for row in power]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O, as the checks use assertions.")
    entropy()
    traces(states())
    print("36 rational comparisons, entropy constants, legal words and 12 traces OK")
