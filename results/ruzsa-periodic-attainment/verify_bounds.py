"""Finite consistency checks for the inequalities in the upper bound."""

from fractions import Fraction


def minimum_projection(j):
    return max(2, (2*j)//5+1)


def check_rounding():
    for j in range(2, 10001):
        t = minimum_projection(j)
        assert 3*((j+1-t)//2) <= j
        assert 4*(j+1-t) <= 3*j
        if 24*(t-1) <= 7*j:
            assert j in (4, 7)
    for g in range(1, 10001, 8):
        for step in (1, 2, 4):
            j = g*step
            min_y = (3*j)//8+1
            maximum = Fraction((j+1-min_y)//2, j)
            if step == 4:
                correction = Fraction(-1, 4*j)
            elif step == 1 and g % 16 == 1:
                correction = Fraction(-5, 16*g)
            else:
                correction = Fraction(3, 16*g)
            assert maximum == Fraction(5, 16)+correction
    for h in range(5, 250, 4):
        for r in range(2, 9):
            b = Fraction(h, 2*h+1)
            f = Fraction(1, 2)
            for i in range(r+1):
                assert b == f + Fraction((-1)**(i+1), 2**(i+1)*(2*h+1))
                assert h*b == f*(h-1)+(1-b)/2
                b = (1-b)/2
                f = (1-f)/2


def rotate(mask, i, n):
    return ((mask << i) & ((1 << n)-1)) | (mask >> (n-i))


def parity_examples(max_n):
    """All nonempty subsets. The bit mask twice stores sums hit by >=2 ordered pairs."""
    total = critical = 0
    for n in range(2, max_n+1, 2):
        even = sum(1 << i for i in range(0, n, 2))
        for subset in range(1, 1 << n):
            total += 1
            size = subset.bit_count()
            if 2*size > n:
                continue
            left, sums, twice = subset, 0, 0
            while left:
                bit = left & -left
                shifted = rotate(subset, bit.bit_length()-1, n)
                twice |= shifted & sums
                sums |= shifted
                left ^= bit
            if sums.bit_count() != 2*size-1:
                continue
            if sums == twice and any(rotate(sums, i, n) == sums for i in range(1, n)):
                continue
            critical += 1
            assert 2*(sums & even).bit_count() > sums.bit_count(), (n, subset)
    return total, critical


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    check_rounding()
    total, critical = parity_examples(18)
    print("Rounding checks passed")
    print("Nonempty subsets in even orders through 18", total)
    print("Cases satisfying the hypotheses of Lemma 9", critical)
