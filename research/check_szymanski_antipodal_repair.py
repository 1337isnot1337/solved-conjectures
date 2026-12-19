from itertools import combinations, permutations
from collections import defaultdict
def interval(z, order):
    times=[i for i,j in enumerate(order) if z>>j&1]
    if not times or len(times)!=times[-1]-times[0]+1:return None
    return times[0],times[-1]+1
def trails(starts,order):
    v={}
    for x in starts:
        loc=x
        v[x]=[("s",x),x]
        for j in order:
            loc^=1<<j
            v[x].append(loc)
        v[x].append(("t",x))
    return v
def route(starts,order,center,leaves):
    ts=trails(starts,order)
    at={}
    suc={}
    for x,p in ts.items():
        for i in range(1,len(p)-1):
            edge=p[i-1],p[i]
            assert edge not in suc
            suc[edge]=(p[i],p[i+1])
            at[x,p[i]]=edge
    now=0
    groups=defaultdict(list)
    for x in leaves:
        l,r=interval(x^center,order)
        now=l if l>=now else r
        assert l<=now<=r
        groups[now].append(x)
    for t,group in groups.items():
        v=ts[center][t+1]
        ids=[at[x,v] for x in (center,*group)]
        exits=[suc[x] for x in ids]
        for x,y in zip(ids,exits[1:]+exits[:1]):suc[x]=y
    cyc=[center,*leaves]
    expected={x:cyc[(i+1)%len(cyc)] for i,x in enumerate(cyc)}
    used=set()
    for x in starts:
        e=("s",x),x
        while e in suc:
            assert e not in used
            used.add(e);e=suc[e]
        assert e[1]==("t",expected[x])
def order_for(u,v,n):
    ss=[u&~v,u&v,v&~u,((1<<n)-1)&~(u|v)]
    return [j for s in ss for j in range(n) if s>>j&1]
tot=0
for n in range(2,6):
    for a,b,c in combinations(range(1<<n),3):
        order=order_for(a^b,c^b,n)
        for leaves in ((a,c),(c,a)):
            route((a,b,c),order,b,leaves)
            tot+=1
ct=0
for k in (4,5):
    cols=[1<<i for i in range(k-1)]
    cols+=( [i for i in range(1,1<<(k-1)) if i not in cols] )[:k-1]
    S=[0]+[sum((v>>i&1)<<j for j,v in enumerate(cols)) for i in range(k-1)]
    for order in permutations(range(len(cols))):
        T={0}
        while True:
            U=T | {i for i in range(k) for j in T if interval(S[i]^S[j],order)}
            if U==T:break
            T=U
        assert len(T)<k
        ct+=1
print(f"PASS {tot} three-cycle routings, {ct} obstructed coordinate orders")
