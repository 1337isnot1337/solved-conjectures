"""Finite checks for the non-universal core routing construction."""
from random import Random

def route(sat, opts, cap):
    """Unit label capacities via augmenting paths on the actual layered network."""
    n=sat+len(opts)*2+len(cap)+2
    s=n-2;t=n-1
    adj=[{} for _ in range(n)]
    def arc(a,b,c):
        adj[a][b]=c
        adj[b].setdefault(a,0)
    for v in range(sat):arc(s,v,2)
    for i,(A,B) in enumerate(opts):
        u=sat+2*i
        arc(u,u+1,1)
        for a in A:arc(a,u,2*sat+1)
        for b in B:arc(u+1,sat+2*len(opts)+b,2*sat+1)
    for j,c in enumerate(cap):arc(sat+2*len(opts)+j,t,c)
    count=0
    while True:
        Q=[s]; parent={s:-1}
        for u in Q:
            for v,c in adj[u].items():
                if c and v not in parent:
                    Q.append(v);parent[v]=u
        if t not in parent:break
        v=t
        while v!=s:
            a=parent[v];adj[a][v]-=1;adj[v][a]+=1;v=a
        count+=1
    called=[]
    for i,(A,B) in enumerate(opts):
        u=sat+2*i
        if adj[u][u+1]:continue
        a=next(a for a in A if adj[u][a])
        b=next(b for b in B if adj[sat+2*len(opts)+b][u+1])
        called.append((i,a,b))
    return count,called

def mincut(sat, opts, cap):
    return min(2*(sat-U.bit_count())+sum(cap[j] for j in range(len(cap)) if V>>j&1)
               +sum(any(U>>a&1 for a in A) and any(not(V>>b&1) for b in B) for A,B in opts)
               for U in range(1<<sat) for V in range(1<<len(cap)))

def parity_lift(k, s, trees, links):
    # trees lists triples (label,core,core); links lists (label,satellite,core)
    pairs={l:(u,v) for l,u,v in trees[0]}
    for l,a,b in links:pairs[l]=(k+a,b)
    parity=[0]*(k+s)
    for i,j in pairs.values():
        parity[i]^=1;parity[j]^=1
    wait=set(range(k))
    forest={i:{} for i in range(k)}
    for l,i,j in trees[1]:
        forest[i][j]=l;forest[j][i]=l
    while len(wait)>1:
        i=next(i for i in wait if len(forest[i])==1)
        j,l=next(iter(forest[i].items()))
        if parity[i]:pairs[l]=(i,j);parity[i]^=1;parity[j]^=1
        wait.remove(i);del forest[j][i]
    assert not any(parity)
    return pairs

def main():
    rng=Random(67051)
    for _ in range(350):
        k=rng.randint(2,5); n=rng.randint(1,5)
        opts=[(tuple(i for i in range(n) if rng.random()<.3),
               tuple(i for i in range(k) if rng.random()<.5))
              for j in range(rng.randint(2,20))]
        cap=[rng.randint(0,4) for i in range(k)]
        total,selected=route(n,opts,cap)
        assert mincut(n,opts,cap)==total
        assert len(selected)==total
    positive=arbitrary=0
    for _ in range(200):
        k=rng.randint(3,6);n=rng.randint(1,5)
        opts=[]
        for a in range(n):
            # At least four private labels from each satellite to some cores.
            for j in range(4):
                B=tuple(i for i in range(k) if rng.random()<.5)
                opts.append(((a,),B or (rng.randrange(k),)))
        cap=[2*n]*k
        total,selected=route(n,opts,cap)
        assert total==2*n
        first=[(len(opts)+j,j,j+1) for j in range(k-1)]
        # A second copy of the same abstract path is permitted; labels differ.
        second=[(len(opts)+k-1+j,j,j+1) for j in range(k-1)]
        pairs=parity_lift(k,n,(first,second),selected)
        assert len(pairs)>=k-1+2*n
        degree=[0]*(k+n)
        for u,v in pairs.values():degree[u]+=1;degree[v]+=1
        assert all(x>=2 and x%2==0 for x in degree)
        assert degree[k:]==[2]*n
        arbitrary+=all(any(i not in B for _,B in opts) for i in range(k))
        positive+=1
    print(f"Checked 350 exact routing min-cuts and {positive} parity lifts ({arbitrary} without a universally seen core in the input lists).")

if __name__=="__main__":
    main()
