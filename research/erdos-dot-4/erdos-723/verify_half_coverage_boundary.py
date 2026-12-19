#!/usr/bin/env python3
"""Enumerate compatible arcs for one explicit affine hyperoval at each order."""
from itertools import combinations
from collections import Counter
from verify_two_line_modular_words import plane, mul

def check(q, disjoint_only=False):
    I,L=plane(2,q)
    d,s=q//2,q//2+1
    squares=[mul(t,t,2,q) for t in range(q)]
    c=next(a for a in range(q) if a not in {t^u for t,u in enumerate(squares)})
    inv={a:next(b for b in range(1,q) if mul(a,b,2,q)==1) for a in range(1,q)}
    H=set()
    for x,y,z in [(t,u,1) for t,u in enumerate(squares)]+[(1,0,0),(0,1,0)]:
        div=inv[x^y^(c*z)]
        H.add(q*mul(x,div,2,q)+mul(y,div,2,q))
    assert len(H)==q+2
    ls=[sum(x in H for x in row) for row in L]
    assert set(ls)=={0,2}
    outside=sorted(set(range(q*q))-H) if disjoint_only else list(range(q*q))
    n=len(outside)
    pair={}
    conn=[0]*n
    for i,j in combinations(range(n),2):
        l,=set(I[outside[i]])&set(I[outside[j]])
        if ls[l]==2:
            pair[i,j]=l
            conn[i]|=1<<j
    counts=Counter()
    def scan(A,C,pairs):
        if len(A)==s:
            counts['arcs']+=1
            xout=sum(x not in H for x in A)
            counts['disjoint']+=xout==s
            if xout*(s-2)<s:
                return
            counts['intersection-eligible']+=1
            forced=set(pairs)
            for x in A:
                forced.update(l for l in I[outside[x]] if ls[l]==0)
            width_lower=(s*(q+1)-s*(s+1)//2+q)//(q+1)
            actual=Counter(l//q for l in forced)
            w=max(actual.values())
            if max(w,width_lower)>=d:
                return
            counts['width-eligible']+=1
            pts={outside[x] for x in A}
            if max(sum(l in forced for l in row) for x,row in enumerate(I) if x not in pts)>=d:
                return
            counts['coverage-eligible']+=1
            return
        while C.bit_count()>=s-len(A):
            low=C&-C
            C-=low
            x=low.bit_length()-1
            new=[pair[i,x] for i in A]
            if len(new)!=len(set(new)) or any(l in pairs for l in new):
                continue
            scan(A+[x],C&conn[x],pairs.union(new))
    scan([],(1<<n)-1,set())
    label='disjoint-only search' if disjoint_only else 'full intersection search'
    print(f'AG(2,{q}), one explicit hyperoval, {label}: {counts["arcs"]} '
          f'compatible {s}-arcs ({counts["disjoint"]} disjoint); '
          f'{counts["intersection-eligible"]} pass overlap, {counts["width-eligible"]} pass width, '
          f'{counts["coverage-eligible"]} also pass exterior coverage.',flush=True)

if __name__=='__main__':
    check(4)
    check(8)
    check(16, disjoint_only=True)
