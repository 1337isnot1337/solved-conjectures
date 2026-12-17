"""Independent small checks of the constructive universal-core quotient."""
from random import Random

def hall(neighbors, m):
    owner={}
    def aug(i, seen):
        for v in neighbors[i]:
            for j in range(m[v]):
                p=v,j
                if p in seen: continue
                seen.add(p)
                if p not in owner or aug(owner[p],seen):
                    owner[p]=i
                    return True
        return False
    if not all(aug(i,set()) for i in range(len(neighbors))):
        return None
    return {i:v for (v,j),i in owner.items()}

def direct(n, m, edges, t):
    for D in range(1<<n):
        live=[v for v in range(n) if not(D>>v&1)]
        clipped=[tuple(v for v in e if not(D>>v&1)) for e in edges]
        w=sum(m[v] for v in range(n) if D>>v&1)
        for rem in range(1<<len(edges)):
            if w+rem.bit_count()>=t*(n+len(edges)):continue
            parent=list(range(n))
            def find(i):
                while i!=parent[i]:
                    i=parent[i]
                return i
            z=0
            for i,e in enumerate(clipped):
                if rem>>i&1: continue
                if not e: z+=1
                else:
                    for v in e[1:]: parent[find(v)]=find(e[0])
            c=len({find(v) for v in live})+z
            if c>1 and w+rem.bit_count()<t*c:return False
    return True

def construct(n,m,edges,cores):
    sat=list(range(cores,n))
    match=hall([tuple(j for j,e in enumerate(edges) if v in e)
                for v in sat for _ in range(2)], [1]*len(edges))
    assert match is not None
    support={}
    used=set(match.values())
    free=[j for j in range(len(edges)) if j not in used]
    b=[0]*n
    if cores>=2:
        for i in range(cores):
            support[free.pop()]=i,(i+1)%cores
            b[i]=1
    for i,v in enumerate(sat):
        a=next(j for j in range(cores) if b[j]< m[j]//2)
        b[a]+=1
        b[v]=1
        support[match[2*i]]=a,v
        support[match[2*i+1]]=a,v
    loops=hall([tuple(v for v in edges[i] if m[v]>1) for i in free],
               [m[v]-b[v] for v in range(n)])
    assert loops is not None
    for j,v in loops.items():support[free[j]]=v,v
    assert len(support)==len(edges)
    counts=[0]*n
    par=list(range(n))
    def root(i):
        while i!=par[i]:i=par[i]
        return i
    for s,(a,v) in support.items():
        assert a in edges[s] and v in edges[s]
        counts[a]+=1
        counts[v]+=1
        par[root(a)]=root(v)
    assert len({root(i) for i in range(n)})==1
    assert all(2<=x<=2*y and not(x%2) for x,y in zip(counts,m))

def main():
    r=Random(465837)
    tested=happy=single=0
    for _ in range(230):
        n=r.randint(2,4)
        c=r.randint(1,n)
        t=r.choice((2,3))
        m=[r.randint(2,16) for v in range(n)]
        if c<n and t==3 and r.random()<0.6:m[r.randrange(c,n)]=1
        edges=[]
        if r.random()<0.3:
            for v in range(c,n): edges.extend([tuple(range(c))+(v,)]*(2*t))
            while len(edges)<t*n: edges.append(tuple(range(c)))
            if len(edges)>14:continue
            m[:c]=[t*(n+len(edges))]*c
        else:
            for _ in range(r.randint(t*n,min(13,t*n+3))):
                e=tuple(range(c))+tuple(v for v in range(c,n) if r.random()<0.6)
                edges.append(e)
        if max(sum(m[v]==1 for v in e) for e in edges)>t-2:continue
        if sum(m[v]//2-(c>=2) for v in range(c))<n-c:continue
        tested+=1
        if direct(n,m,edges,t):
            construct(n,m,edges,c)
            happy+=1
            single+=1 in m
    print(f"Checked {tested} literal toughness screens and {happy} constructive Euler lifts ({single} with singleton satellites).")

if __name__=="__main__":
    main()
