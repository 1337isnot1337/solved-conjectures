"""Exact finite bounds for balanced triples in a median order. Python 3.12."""
from fractions import Fraction
from math import comb

BLOCKS = 120
LIMIT = 200
UNIT = 3**LIMIT


def finite_maxima():
    # table[c][d][i], before suffix maxima, uses the exact degree and
    # the largest possible block index from the two necessary inequalities.
    table = [[[0] * BLOCKS for _ in range(LIMIT)] for _ in range(3)]
    scales = [3**(LIMIT - t) for t in range(LIMIT + 1)]
    for b in range(LIMIT // 2):
        coeff = [comb(b, j) * 2**j for j in range(b + 1)]
        for a in range(LIMIT - 2*b):
            total = 0
            tails = []
            for w in reversed(coeff):
                total += w
                tails.append(total)
            assert total * scales[a+b] == UNIT
            base = a + 2*b
            for effective in range(base, min(LIMIT, 2*(a+b))):
                p = tails[a+b-1-effective//2] * scales[a+b]
                for c in range(min(2, effective-base) + 1):
                    f = effective - base - c
                    d = effective + 2*f
                    if d >= LIMIT:
                        continue
                    i = min((2*d-c)//3, 2*b + 4*f + c, BLOCKS-1)
                    table[c][d][i] = max(table[c][d][i], p)
            coeff = [2*x + y for x, y in zip(coeff+[0], [0]+coeff)]
    for scores in table:
        for d in reversed(range(LIMIT)):
            for i in reversed(range(BLOCKS)):
                if d+1 < LIMIT:
                    scores[d][i] = max(scores[d][i], scores[d+1][i])
                if i+1 < BLOCKS:
                    scores[d][i] = max(scores[d][i], scores[d][i+1])
    return table


def dense_bound():
    # n times a single vertex failure probability, maximized at small orders.
    worst = Fraction(0)
    for n in range(1, 253):
        for d in range(7*n//17+1, n):
            mass = 0
            for j in range(3):
                k = (n+j)//3
                if k:
                    mass += k*sum(comb(k-1, h)*comb(n-k, d-h)
                                  for h in range(d//2+1, min(k, d+1)))
            worst = max(worst, Fraction(mass, comb(n-1, d)))
    assert worst == Fraction(390, 437)
    assert 253*Fraction(8, 9)**52 < 1
    assert (Fraction(254, 253)**34 * Fraction(8, 9)**7) < 1
    print('Maximum scaled probability for small dense graphs:', worst)


def main():
    dense_bound()
    assert Fraction(8, 9)**3 < Fraction(11, 12)**4
    error = (3*BLOCKS*Fraction(8, 9)**(LIMIT//2)
             + 36*Fraction(11, 12)**BLOCKS)
    assert error < Fraction(4, 1000)
    bounds = finite_maxima()
    for degree, ceiling in [(0, 2800), (12, 1990), (28, 910)]:
        rows = zip(*(scores[degree] for scores in bounds))
        finite = sum(max(x+y+z, 3*y) for x, y, z in rows)
        upper = Fraction(finite, UNIT)
        print(degree, 'finite <', (1000000*finite//UNIT+1), 'millionths,',
              'total <', int(1000000*(upper+error))+1, 'millionths')
        assert 1000*upper < ceiling
        assert upper + error < ceiling//1000 + 1


if __name__ == '__main__':
    main()
