"""Audit fixed-template Hall rectangles and real endpoint lifts."""
from random import Random
from itertools import combinations, product


def match(rows,m):
    owner={}
    def aug(i,seen):
        for j in sorted(rows[i]):
            if j in seen:continue
            seen.add(j)
            if j not in owner or aug(owner[j],seen):
                owner[j]=i;return True
        return False
    for i in range(len(rows)):
        if not aug(i,set()):return None
    return owner


def facts(rows,m):
    p=len(rows)
    a=sorted((m-len(R) for R in rows),reverse=True)
    b=sorted((sum(j not in R for R in rows) for j in range(m)),reverse=True)
    uniform=a[0]+b[0]<=m
    ordered=all(a[s-1]<m-s+1 or b[m-s]<s for s in range(1,p+1))
    via=match(rows,m)
    obstruction=any(len(set().union(*(rows[i] for i in T)))<len(T)
                    for k in range(1,p+1) for T in combinations(range(p),k))
    assert (via is None)==obstruction
    assert not uniform or ordered
    assert not ordered or via is not None
    return uniform,ordered,via


def main():
    total=good=sharp=0
    for p,m in [(1,4),(2,4),(3,4),(4,4)]:
        for code in range(1<<(p*m)):
            rows=[{j for j in range(m) if code>>(i*m+j)&1} for i in range(p)]
            a,b,hit=facts(rows,m)
            total+=1;good+=b and not a
        for s in range(1,p+1):
            w=m-s+1
            rows=[set(range(w,m)) if i<s else set(range(m)) for i in range(p)]
            a,b,hit=facts(rows,m)
            assert not a and not b and hit is None
            sharp+=1
    rng=Random(390);literal=partial=0
    for trial in range(1350):
        m=rng.randint(2,10);p=rng.randint(1,m)
        # The abstract visit j has left port j and right port (j+1) mod m.
        E=[set(range(m)) for _ in range(p)]
        X=[set(range(m)) for _ in range(p)]
        for i in range(p):
            for j in range(m):
                if rng.random()<.22:E[i].discard(j)
                if rng.random()<.22:X[i].discard(j)
        rows=[{j for j in range(m) if j in E[i] and (j+1)%m in X[i]} for i in range(p)]
        a=max(m-len(R) for R in E); b=max(m-len(R) for R in X)
        c=max(sum(j not in R for R in E) for j in range(m))
        d=max(sum(j not in R for R in X) for j in range(m))
        mat=match(rows,m)
        if a+b+c+d<=m:assert mat is not None;partial+=a+b>0
        if mat is None:continue
        seq=[]
        for j in range(m):
            seq.append(j)
            if j in mat:seq += [('in',mat[j]),('out',mat[j])]
        assert len(seq)==len(set(seq))==m+2*p
        def legal(u,v):
            if isinstance(u,int) and isinstance(v,int):return u!=v
            if isinstance(u,int):return v[0]=='in' and u in E[v[1]]
            if isinstance(v,int):return u[0]=='out' and v in X[u[1]]
            return u[0]=='in' and v[0]=='out' and u[1]==v[1]
        assert all(legal(u,v) for u,v in zip(seq,seq[1:]+seq[:1]))
        literal+=1
    assert good and partial
    print(f'{total} exhaustively checked compatibility matrices ({good} strictly improved sorted certificates); {sharp} sharp Hall rectangles; {literal} literal endpoint lifts, {partial} certified with nonzero defects')

if __name__=='__main__':
    main()
