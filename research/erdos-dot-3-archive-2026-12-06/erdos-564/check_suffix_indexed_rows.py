"""Check backwards homogeneous windows for suffix-dependent masks."""
from itertools import combinations
from math import comb
from random import Random

def parity(x): return x.bit_count() & 1
def lead(x): return (x&-x).bit_length()-1

def bin_sum(t,d,shift=0):
    return sum(comb(t,s+shift) for s in range(d+1) if s+shift<=t)

def run(rng,d,k,kind,D=0):
    widths=[1+k*min((1<<t)-1,bin_sum(t,D,kind-1)) if kind else 1+k*((1<<t)-1)
            for t in range(d)]
    m=sum(widths)
    terms=[sum(1<<i for i in T) for s in range(D+1)
           for T in combinations(range(m),s)] if kind else []
    if kind:
        # Draw sparse polynomials but compute the same general evaluation.
        seed={}
        def P(j,i,v):
            key=(j if kind==2 else 0,i)
            if key not in seed:
                seed[key]=[rng.choice(terms) for _ in range(8)]
            return sum((v&T)==T for T in seed[key])&1
    rows={}
    def coeff(v):
        if v not in rows:
            j=lead(v)
            rows[v]=[
              sum(P(j,i+q*m,v)<<i for i in range(j))
              if kind else rng.getrandbits(j) for q in range(k)
            ]
        return rows[v]
    W={0}
    offset=m
    for width in widths:
        offset-=width
        constraints=[(row>>offset)&((1<<width)-1) for v in W-{0} for row in coeff(v)]
        # Solve with reverse echelon; do not enumerate a wide block.
        basis={}
        for r in constraints:
            while r and r.bit_length() in basis:
                r^=basis[r.bit_length()]
            if r:
                basis[r.bit_length()]=r
        assert len(basis)<width
        q=next(i for i in range(1,width+1) if i not in basis)
        x=1<<(q-1)
        for i,v in sorted(basis.items()):
            if parity(v&x):
                x|=1<<(i-1)
        assert x and all(not parity(r&x) for r in constraints)
        W.update({v^(x<<offset) for v in W})
    assert len(W)==1<<d
    for a,b in combinations(W-{0},2):
        v=max((a,b,a^b),key=lead)
        u=a&((1<<lead(v))-1) or b&((1<<lead(v))-1)
        assert u and all(not parity(u&r) for r in coeff(v))
    return comb((1<<d)-1,2)

if __name__=='__main__':
    rng=Random(564)
    checked=0
    for kind in range(3):
        for _ in range(96):
            checked+=run(rng,rng.randrange(2,7),rng.randrange(1,4),kind,rng.randrange(3))
    m,j=12,6
    reflected={sum(((v>>(m-1-i))&1)<<i for i in range(j))
               for v in range(1<<j,1<<m,1<<(j+1))}
    assert len(reflected)==1<<(m-j-1)
    print('window constructions:',288)
    print('exact plane-query checks:',checked)
    print('reflected coefficient patterns:',len(reflected))
