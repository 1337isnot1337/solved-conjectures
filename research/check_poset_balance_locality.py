from fractions import Fraction
from functools import lru_cache
from math import comb
from random import Random

rng = Random(19203)

def build(n, w):
    pred = [0] * n
    for j in range(n):
        for i in range(j):
            if j-i > w or rng.randrange(3) == 0:
                pred[j] |= (1 << i) | pred[i]
    return pred

def count(pred):
    @lru_cache(None)
    def cnt(I, J, x=-1, y=-1):
        if I == J:
            return 1
        t, total = J ^ I, 0
        while t:
            b = t & -t
            j = b.bit_length()-1
            t ^= b
            if pred[j] & ~I:
                continue
            if j == y and not (I >> x & 1):
                continue
            total += cnt(I | b, J, x, y)
        return total
    return cnt

def ideal(pred, I):
    return all(not (x & ~I) for i,x in enumerate(pred) if (I >> i & 1))

def main():
    atoms = loose = windows = trials = weights = 0
    for _ in range(100):
        n = rng.randint(16, 35)
        pred = build(n, rng.choice((1,2,2,3)))
        D = max(sum(1 for i in range(n) if i != j and not (pred[max(i,j)] >> min(i,j) & 1)) for j in range(n))
        if D == 0 or 2*D > n:
            continue
        trials += 1
        cnt = count(pred)
        full = (1 << n)-1
        q = Fraction(1, comb(2*D,D))
        groups = [{0}]
        for i in range(n):
            groups.append({I | (1 << j) for I in groups[-1]
                           for j in range(n) if not (I >> j & 1) and not (pred[j] & ~I)})
        for i in range(n-2*D+1):
            M = (1 << (i+D))-1
            c = comb(2*D,D)
            for I in groups[i]:
                for J in groups[i+2*D]:
                    assert not (I & ~M) and not (M & ~J)
                    assert cnt(I,M) * cnt(M,J) * c >= cnt(I,J)
                    atoms += 1
        for _ in range(10):
            if n <= 4*D+2:
                break
            l = rng.randrange(D,n-3*D-1)
            r = rng.randrange(l+2*D+2,n-D+1)
            feasible = [(a,b) for a in range(l+2*D,r-2*D) for b in range(a+1,r-2*D) if not (pred[b] >> a & 1)]
            if feasible:
                x,y = rng.choice(feasible)
                s,t = x-D,y+1+D
                L,R = (1 << l)-1,(1 << r)-1
                z = Fraction(cnt(0,full,x,y),cnt(0,full))
                c = Fraction(cnt(L,R,x,y),cnt(L,R))
                assert abs(z-c) <= (1-q)**((s-l)//D)+(1-q)**((r-t)//D)
                windows += 1
            central = [(a,b) for a in range(l+D,r-D) for b in range(a+1,r-D)]
            if not central:
                continue
            x,y = rng.choice(central)
            vals = []
            weight_denom = comb(r-l+4*D, 2*D) * comb(r-l+2*D, 2*D)
            for I in groups[l]:
                for J in groups[r]:
                    assert not (I&~J) and not (I>>x&1) and (J>>y&1)
                    vals.append(Fraction(cnt(I,J,x,y),cnt(I,J)))
                    assert weight_denom * cnt(0,I)*cnt(I,J)*cnt(J,full) >= cnt(0,full)
                    weights += 1
            val = Fraction(cnt(0,full,x,y),cnt(0,full))
            assert min(vals) <= val <= max(vals)
            loose += 1
    print(f"PASS {trials} finite posets; {atoms} conditional resets; {windows} shrinking-window comparisons; {loose} exact boundary ranges; {weights} joint state weight floors")

if __name__ == "__main__":
    main()
