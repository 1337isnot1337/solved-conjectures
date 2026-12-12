from itertools import combinations,product
from collections import defaultdict,Counter

def projective(q=11):
    # Work in F_11[X]/(X^5-2). Search for a generator of the projective group.
    M = sum(q**k for k in range(5))
    identity=(1,0,0,0,0)
    def norm(v):
        r=pow(next(x for x in v if x%q),-1,q)
        return tuple(x*r%q for x in v)
    def step(v,a):
        return norm((a*v[0]+2*v[4],)+tuple(a*v[i]+v[i-1] for i in range(1,5)))
    for a in range(1,q):
        logs={}
        v=identity
        while v not in logs:
            logs[v]=len(logs)
            v=step(v,a)
        if len(logs)==M:break
    assert v==identity and len(logs)==M
    labels=[logs[norm((a,1,0,0,0))] for a in range(q)]+[0]
    print("labels",labels,M)
    from itertools import combinations_with_replacement
    all4=[sum(s)%M for s in combinations_with_replacement(labels,4)]
    assert len(set(all4))==len(all4)
    short={(x-y)%M for x,y in product(labels,repeat=2)}
    pairs=defaultdict(set)
    count=Counter()
    for x in combinations(labels,3):
        for y in combinations([z for z in labels if z not in x],3):
            g=(sum(x)-sum(y))%M
            assert g not in short
            count[g]+=1
            for a,b in combinations(x+y,2):
                key=tuple(sorted(((a,a in x),(b,b in x))))
                assert key not in pairs[g]
                pairs[g].add(key)
    print("four",len(all4),"six",sum(count.values()),"hist",Counter(count.values()))

def graph(t,seed,k):
    from random import Random
    gen=Random(seed)
    def norm(v):
        r=pow(next(x for x in v if x%t),-1,t)
        return tuple(x*r%t for x in v)
    def dot(a,b):
        return sum(x*y for x,y in zip(a,b))%t
    def cross(a,b):
        return norm(tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3)))
    Q=[(1,x,y) for x,y in product(range(t),repeat=2)]+[(0,1,x) for x in range(t)]+[(0,0,1)]
    V={v for v in Q if dot(v,v)}
    assert len(V)==t*t
    tangents=[v for v in Q if v not in V]
    pairs=[]
    anchors=[]
    for a in gen.sample(tangents,k):
        u,v=gen.sample(sorted(x for x in V if not dot(a,x)),2)
        pairs.append((u,v))
        anchors.extend([u,v])
    if len(set(anchors))<2*k or any(not dot(a,b) for a,b in combinations(anchors,2)):
        return
    def tri(x,y):
        return tuple(sorted([x,y,cross(x,y)]))
    V=sorted(V)
    base=sorted({tri(x,y) for x,y in combinations(V,2) if not dot(x,y)})
    special=set()
    for x in anchors:
        for y in anchors:
            if x==y:continue
            u=cross(x,y)
            if dot(u,u):
                T=tri(x,u)
                if T in special:return
                special.add(T)
    middle=set()
    for x,y in pairs:
        for a in V:
            if dot(x,a):continue
            b=cross(y,a)
            if not dot(b,b):continue
            T=tri(a,b)
            if T in middle or set(T)&set(anchors):return
            middle.add(T)
    extra=(-1,0,0)
    V.append(extra)
    def orient(T,change=False):
        x,y,z=T
        for a,b in [(x,y),(y,z),(z,x)]:
            if change:a,b=b,a
            adj[a,b]=T
    adj={}
    for T in base:orient(T)
    for u,v in pairs:orient((extra,u,v))
    nbr={x:set() for x in V}
    for a,b in adj:
        nbr[a].add(b);nbr[b].add(a)
    cycles=set()
    for a,c in combinations(V,2):
        for b,d in combinations(nbr[a]&nbr[c],2):
            cycles.add(frozenset((frozenset((a,b)),frozenset((b,c)),frozenset((c,d)),frozenset((d,a)))))
    for C in cycles:
        fixed=[]
        for e in C:
            a,b=tuple(e)
            fixed.append(adj.get((a,b),adj.get((b,a))))
        if all(extra not in T for T in fixed):
            return
        if extra not in set().union(*C) and len(set(fixed)&middle)!=1:return
        if extra in set().union(*C) and len(set(fixed)&special)!=2:return
    print("PASS",t,seed,k,len(base),len(cycles),len(middle),len(special),pairs)
    return True
if __name__=='__main__':
    projective()
    for t in (13,17,19):
        if any(graph(t,seed,3) for seed in range(5000)):break
