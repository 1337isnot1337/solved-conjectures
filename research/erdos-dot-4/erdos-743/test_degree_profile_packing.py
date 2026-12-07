"""Separate labeled degree balancing, cut feasibility, and exact packing."""
from collections import defaultdict
from itertools import combinations, product
from test_full_donor_stars import signature, tree

def get_table(n):
    E=list(combinations(range(n),2))
    ts={}
    for k in range(2,n+1):
        d=defaultdict(lambda:defaultdict(list))
        for ix in combinations(range(len(E)),k-1):
            es=tuple(E[i] for i in ix)
            if not tree(es): continue
            vs=sorted({u for e in es for u in e})
            rel={u:i for i,u in enumerate(vs)}
            sh=signature(k,[(rel[u],rel[v]) for u,v in es])
            D=tuple(sum(v in e for e in es) for v in range(n))
            d[sh][D].append(sum(1<<i for i in ix))
        ts[k]=d
    return E,ts

def audit(n):
    E,ts=get_table(n);full=(1<<len(E))-1
    testsets=[sum(1<<j for j,(u,v) in enumerate(E) if ((S>>u)^(S>>v))&1)
              for S in range(1,1<<(n-1))]

    def pack(opts,left):
        if not opts:return left==0
        return any(pack(opts[1:],left^i) for i in opts[0] if left&i==i)

    def cut_ok(opts,X):
        counts=[[(a&X).bit_count() for a in os] for os in opts]
        return sum(map(min,counts))<=X.bit_count()<=sum(map(max,counts))

    def subsets_ok(opts):
        return all(cut_ok(opts,X) for X in range(1,full))

    def witness(tag, fam, prof, opts):
        print(tag,n,'shapes',fam,'rows',prof,
              'options',[len(o) for o in opts],flush=True)
        for d,os in zip(prof,opts):
            print(' ',d,'realizations',[tuple(e for i,e in enumerate(E) if (X>>i)&1) for X in os],flush=True)

    def profiles(tables,i=0,prefix=(),remaining=(n-1,)*n):
        candidates=(remaining,) if i==len(tables)-1 else tables[i]
        for d in candidates:
            if d not in tables[i] or any(a>b for a,b in zip(d,remaining)):continue
            prev=tuple(zip(*prefix)) if prefix else ((),)*n
            if any(prev[j]==prev[j+1] and d[j]>d[j+1] for j in range(n-1)):
                continue
            if i==len(tables)-1:yield prefix+(d,)
            else:
                yield from profiles(tables,i+1,prefix+(d,),
                                    tuple(b-a for a,b in zip(d,remaining)))

    fails=cfails=pairfails=0;reported=False
    for fam in product(*(ts[k] for k in range(n,1,-1))):
        tables=[ts[k][sig] for k,sig in zip(range(n,1,-1),fam)]
        for P in profiles(tables):
            opts=[t[d] for t,d in zip(tables,P)]
            if pack(opts,full):continue
            fails+=1
            if fails==1:witness('balanced failure',fam,P,opts)
            if not all(cut_ok(opts,X) for X in testsets):continue
            cfails+=1
            if cfails==1:witness('graph-cut-feasible failure',fam,P,opts)
            if all(any(a&b==0 for a in A for b in B) for A,B in combinations(opts,2)):
                pairfails+=1
                if pairfails==1:witness('pairwise-and-graph-cut-feasible failure',fam,P,opts)
            if not reported and subsets_ok(opts):
                witness('all edge subsets feasible failure',fam,P,opts)
                reported=True
    print(n,'balanced failures',fails,'graph-cut-feasible failures',cfails,
          'also pairwise feasible',pairfails,'found all-edge-subsets-feasible failure',reported,flush=True)

if __name__=='__main__':
    for n in (4,5,6):audit(n)
