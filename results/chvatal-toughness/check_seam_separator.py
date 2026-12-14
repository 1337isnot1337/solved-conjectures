"""Exact component-count and local-arm replays for seam separators."""
from random import Random

def comps(n,E,D):
    par=list(range(n))
    def root(i):
        while par[i]!=i:i=par[i]
        return i
    for u,v in E:
        if u not in D and v not in D:par[root(u)]=root(v)
    return len({root(i) for i in range(n) if i not in D})

def main():
    rng=Random(8486)
    cuts=arms=0
    for _ in range(350):
        d=rng.randint(2,6)
        rec=[rng.randrange(d) for _ in range(rng.randint(2,9))]
        n=len(rec)
        ends=[(d+3*i,d+3*i+2) for i in range(n)]
        seams=[(i,i+1) for i in range(n-1)]
        if n>=3 and rng.randrange(2):seams.append((n-1,0))
        E=[]
        for i,(a,b) in enumerate(ends):
            E += [(a,a+1),(a+1,b)]+[(x,rec[i]) for x in range(a,b+1)]
        E += [(ends[a][1],ends[b][0]) for a,b in seams]
        q=[tuple(rng.sample(range(d),rng.choice((1,2)))) for j in range(rng.randint(0,4))]
        E += [(d+3*n+j,v) for j,e in enumerate(q) for v in e]
        for _ in range(22):
            D={j for j in range(d) if rng.random()<.45}
            color={j:rng.randrange(d) for j in range(d) if j not in D}
            p=len(set(color.values()))
            gone=D.copy();z=0;Z=0;x=0
            for i,j in enumerate(rec):
                if j in D:
                    Z+=1
                    gone.update(ends[i])
            for a,b in seams:
                u,v=rec[a],rec[b]
                if u in color and v in color and color[u]!=color[v]:
                    gone.add(ends[a][1]);x+=1
            for j,e in enumerate(q):
                nondeleted={color[u] for u in e if u in color}
                if not nondeleted:z+=1
                elif len(nondeleted)>1:
                    gone.add(d+3*n+j);x+=1
            assert len(gone-D)<=2*Z+x
            assert comps(d+3*n+len(q),E,gone)>=p+Z+z
            cuts+=1
        selected={e for e in seams if rng.random()<.5}
        for i,(a,b) in enumerate(ends):
            left=any(y==i for x,y in selected)
            right=any(x==i for x,y in selected)
            paths=[(a,a+1,b)] if not(left and right) else [(a,), (a+1,b)]
            assert sorted(v for T in paths for v in T)==list(range(a,b+1))
            assert all((u,v) in E for T in paths for u,v in zip(T,T[1:]))
            if left: assert paths[0][0]==a
            if right: assert paths[-1][-1]==b
            arms+=1
    print(f"Checked {cuts} explicit seam-partition cuts and {arms} local path-arm covers.")

if __name__=="__main__":
    main()
