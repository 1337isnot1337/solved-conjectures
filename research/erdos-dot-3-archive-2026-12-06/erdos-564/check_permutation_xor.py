"""Independent rank and selector checks for XOR of coordinate-flag labels."""
from collections import defaultdict
from itertools import combinations, permutations
from random import Random

def rank(rows):
    base={}
    for x in rows:
        while x and x.bit_length() in base:
            x^=base[x.bit_length()]
        if x:
            base[x.bit_length()]=x
    return len(base)

def planes(d):
    return sorted({tuple(sorted((x,y,x^y))) for x,y in combinations(range(1,1<<d),2)})

def choose(D,order):
    for k in order:
        if any(v>>k&1 for v in D):
            (w,) = [v for v in D if not(v>>k&1)]
            return w
    raise AssertionError(D)

def formula(d): return 3**d-d*(1<<(d-1))-(1<<d)

def check_ranks():
    n=0
    for d in range(2,7):
        by_support=defaultdict(list)
        for a,b,c in planes(d):
            by_support[a|b].append((a,b,c))
        total=0
        for S,Ds in by_support.items():
            cols={v:i for i,v in enumerate(v for v in range(1,S) if v&S==v)}
            rows=[sum(1<<cols[v] for v in D if v!=S) for D in Ds]
            s=S.bit_count()
            assert rank(rows)==(1<<s)-s-1
            total+=rank(rows)
            n+=1
        assert total==formula(d)
    for d in range(2,6):
        Ds=planes(d)
        cols=[]
        for pi in permutations(range(d)):
            groups=defaultdict(int)
            for j,D in enumerate(Ds):
                groups[choose(D,pi)] |= 1<<j
            cols.extend(groups.values())
        assert rank(cols)==formula(d)
    return n

def check_blocks():
    rng=Random(564)
    n=0
    for d in range(2,6):
        for b in range(1,5):
            M=d*b
            blocks=[list(range(j*b,(j+1)*b)) for j in range(d)]
            seen=set()
            for v in range(1,1<<b):
                Ws=[sum(v<<(i*b) for i in range(d) if a>>i&1) for a in range(1<<d)]
                assert not seen.intersection(Ws[1:])
                seen.update(Ws[1:])
                for _ in range(4):
                    pi=rng.sample(list(range(M)),M)
                    ind=sorted(range(d),key=lambda j:min(pi.index(k) for k in blocks[j] if (v>>(k-j*b))&1))
                    for D in planes(d):
                        assert choose(tuple(Ws[a] for a in D),pi)==Ws[choose(D,ind)]
                        n+=1
    return n

if __name__=='__main__':
    print('support-component rank checks:',check_ranks())
    print('block-lift selector checks:',check_blocks())
