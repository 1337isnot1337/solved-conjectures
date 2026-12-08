#!/usr/bin/env python3
"""Check the subfield-slope exception in AG(2,16) by exact arithmetic."""

def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & 16:
            x ^= 0b10011
    return z

def directions(x, y, alpha):
    return x, y, x ^ y, x ^ mul(alpha,y)

def main():
    from collections import Counter
    alpha = next(a for a in range(2,16) if (mul(a,a)^a^1)==0)
    h = {0,1,alpha,alpha^1}
    assert {mul(alpha,x) for x in h} == h
    delta = next(directions(x,y,alpha) for x in range(16) for y in range(16)
                 if all(t not in h for t in directions(x,y,alpha)))
    neg = [{t ^ a for a in h} for t in delta]
    totals = Counter(sum((t in h) - (t in neg[i]) for i,t
                         in enumerate(directions(x,y,alpha)))
                     for x in range(16) for y in range(16))
    assert totals == {-4: 16, 0: 224, 4: 16}
    print(f'alpha={alpha}, H={sorted(h)}, negative coset labels={delta}, point outputs={dict(sorted(totals.items()))}')

if __name__=='__main__':
    main()

def nullity_checks():
    # Binary polynomials x^m + ... + 1, including an irreducible for m=6.
    polynomials = {2:0b111, 3:0b1011, 4:0b10011, 6:0b1000011}
    for m, poly in polynomials.items():
        q = 1 << m
        def times(x, y):
            z = 0
            while y:
                if y & 1:
                    z ^= x
                y >>= 1
                x <<= 1
                if x & q:
                    x ^= poly
            return z

        slopes = {}
        for a in range(2,q):
            b, s = times(a,a), 1
            while a != b:
                b, s = times(b,b), s+1
                assert s <= m
            slopes.setdefault(s,a)
        for s,a in sorted(slopes.items()):
            table = [times(a,y) for y in range(q)]
            basis = {}
            for x in range(q):
                for y in range(q):
                    row = (1<<x) | (1<<(q+y)) | (1<<(2*q+(x^y))) | (1<<(3*q+(x^table[y])))
                    while row:
                        pivot = row.bit_length()
                        if pivot not in basis:
                            basis[pivot] = row
                            break
                        row ^= basis[pivot]
            dim = 4*q-len(basis)
            t = m//s
            assert dim == 2*m+3+s*t*(t-1)//2
            print(f'q={q}, alpha={a}, subfield degree={s}, binary nullity={dim}')

if __name__ == '__main__':
    nullity_checks()
