"""Exact finite replays of intersection ranks and per-set repair ranks."""
from fractions import Fraction
from itertools import combinations
from random import Random
def extend(W, v):
    return W | frozenset(x ^ v for x in W)


def spaces(m, d):
    lower = {frozenset((0,))}
    for _ in range(d):
        lower = {extend(W, v) for W in lower for v in range(1, 1 << m)
                 if v not in W}
    return sorted(lower, key=lambda W: tuple(sorted(W)))


def echelon(rows):
    result = {}
    for v in rows:
        while v:
            p = v.bit_length()-1
            if p not in result:
                result[p] = v
                break
            v ^= result[p]
    return result


def gaussian(m,d):
    if not 0 <= d <= m:
        return 0
    z = Fraction(1)
    for i in range(d):
        z *= Fraction((1 << (m-i))-1, (1 << (d-i))-1)
    assert z.denominator == 1
    return z.numerator


def p(d):
    return ((1 << d)-1)*((1 << d)-2)//6


def k(d):
    return p(d) - (1 << d) + 1 + d


def check(m,d):
    planes = spaces(m,2)
    W = spaces(m,d)
    mask = lambda D: sum(1 << (x-1) for x in D-{0})

    local = [[D for D in planes if D <= U] for U in W]
    left = local[0]
    j_counts = [0]*(d+1)
    for U,right in zip(W,local):
        n = len(W[0]&U).bit_length()-1
        j_counts[n] += 1
        # Span of the two relation spaces = union of their bases.
        def relations(P):
            piv = {}
            for i,D in enumerate(P):
                v, rel = mask(D), 1 << planes.index(D)
                while v:
                    q = v.bit_length()
                    if q not in piv:
                        piv[q]=(v,rel)
                        break
                    a,b=piv[q]
                    v ^= a
                    rel ^= b
                if not v:
                    yield rel
        a,b = list(relations(left)),list(relations(right))
        assert len(a) == len(b) == k(d)
        assert len(echelon(a+b)) == 2*k(d)-k(n)
    for j,N in enumerate(j_counts):
        assert N == gaussian(d,j)*gaussian(m-d,d-j)*(1 << ((d-j)**2))

    rng = Random(564)
    for _ in range(120):
        S = sorted([0]+rng.sample(range(1,1<<m),rng.randrange(3,min(1<<m,18))))
        S_vocab = {a:i-1 for i,a in enumerate(S) if a}
        X = {}
        rows = []
        for a,b in combinations(S,2):
            key = a ^ b
            constraint = (0 if not a else 1 << S_vocab[a]) ^ (1 << S_vocab[b])
            rows.append(X.setdefault(key,constraint) ^ constraint)
        hdim = len(S)-1-len(echelon(rows))
        triangle_rows = [(1 << (a^b)) ^ (1 << (a^c)) ^ (1 << (b^c))
                         for a,b,c in combinations(S,3)]
        assert len(echelon(triangle_rows)) == len(X)-hdim
    print(f"m={m}, d={d}: {len(W)} overlaps and 120 repair-rank checks passed")


if __name__ == "__main__":
    for m,d in [(4,3),(5,3),(6,3),(6,4)]:
        check(m,d)
