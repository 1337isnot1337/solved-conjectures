"""Check binary-trie extremality and simultaneous active-window capture."""
from functools import cache, reduce
from itertools import combinations, product
from random import Random

@cache
def capacity(a,b):
    if min(a,b)==1:
        return 0
    return 1+max(capacity(a//2,b),capacity(a,b//2),
                 min(capacity(a-1,b),capacity(a,b-1)))

def f2(v,L): return (v & L).bit_count()&1

def span(B):
    W={0}
    for v in B: W|={v^x for x in W}
    return W

def observe(F,k,A):
    out=[]
    for i,L in enumerate(F):
        col=tuple(f2(x,L) for x in A)
        if min(col)!=max(col):
            out.append((i,col))
            if len(out)==k: break
    return tuple(out)

def capture(Fs,ks,m):
    U=set(range(1<<m)); chosen=[]; K=sum(ks)
    while len(U)>1:
        if len(U)<1<<K:
            chosen.append(min(U-{0})); break
        def mask(L):
            return sum(f2(v,L)<<i for i,v in enumerate(sorted(U)))
        E={0}; reps=[]
        for F,k in zip(Fs,ks):
            picked=0
            for L in F:
                u=mask(L)
                if u not in E:
                    E|={u^v for v in E}
                    reps.append(L); picked+=1
                    if picked==k: break
            assert picked==k
        x=next(v for v in U if all(f2(v,L) for L in reps))
        chosen.append(x)
        U={v for v in U if all(not f2(v,L) for L in reps)}
    assert len(chosen)==(m+K-1)//K
    return chosen

def tree_max(d, labels, prefix=()):
    if d==0: return (1,1)
    L=tree_max(d-1,labels,prefix+(0,))
    R=tree_max(d-1,labels,prefix+(1,))
    a,b=labels[prefix]
    return tuple(max(L[c],R[c],(L[c] if a==c else 1)+(R[c] if b==c else 1)) for c in (0,1))

def check_tree(m,rng):
    labels={p:(rng.randrange(2),rng.randrange(2))
            for n in range(m) for p in product(range(2),repeat=n)}
    verts=list(product(range(2),repeat=m))
    triples=[]
    for A in combinations(verts,3):
        j=next(i for i in range(m) if len({x[i] for x in A})==2)
        a=labels[A[0][:j]][sum(x[j] for x in A)-1]
        triples.append((frozenset(A),a))
    best=[1,1]
    for k in range(2,len(verts)+1):
        for A in combinations(verts,k):
            S=frozenset(A); C={c for e,c in triples if e<=S}
            for c in range(2):
                if C<={c}: best[c]=k
    assert tuple(best)==tree_max(m,labels)

def main():
    rng=Random(564)
    assert all(capacity(a,b)==min(a,b)-2+(max(a,b).bit_length()-1)
               for a,b in product(range(2,65),repeat=2))
    for _ in range(45):check_tree(3,rng)
    total=0
    for _ in range(180):
        m=rng.randrange(3,8); h=rng.randrange(1,4)
        Fs=[]
        for _ in range(h):
            F=[]
            while len(F)<m:
                F.append(rng.choice(sorted(set(range(1,1<<m))-span(F))))
            Fs.append(F)
        ks=[rng.choice((1,1,2)) for _ in range(h)]
        B=capture(Fs,ks,m)
        words=list(product(range(2),repeat=len(B)))
        xs={w:reduce(int.__xor__,(v*b for v,b in zip(B,w)),0)
            for w in words}
        signatures={}
        for A in combinations(words,3):
            j=next(i for i in range(len(B)) if len({w[i] for w in A})==2)
            key=(A[0][:j],tuple(w[j] for w in A))
            val=tuple(observe(F,k,[xs[w] for w in A]) for F,k in zip(Fs,ks))
            assert val==signatures.setdefault(key,val)
            total+=1
    print('exact asymmetric capacities:',63**2)
    print('random trees checked by explicit vertex subsets: 45')
    print('actual triple signatures tested:',total)

if __name__=='__main__':
    main()
