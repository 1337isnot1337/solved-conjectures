"""Finite checks for parity-block contraction and expansion."""
from random import Random

def comps(n,E,D):
    par=list(range(n))
    def find(i):
        while par[i]!=i:i=par[i]
        return i
    for u,v in E:
        if u not in D and v not in D:par[find(u)]=find(v)
    return len({find(i) for i in range(n) if i not in D})

def parity_block(T, parity):
    adj={v:{} for v in parity}
    for j,(a,b) in enumerate(T):
        adj[a][b]=j;adj[b][a]=j
    ans=[]
    while len(adj)>1:
        a=next(i for i in adj if len(adj[i])==1)
        b,j=next(iter(adj[a].items()))
        if parity[a]:
            ans.append((a,b))
            parity[a]^=1;parity[b]^=1
        del adj[a];del adj[b][a]
    assert not any(parity.values())
    return ans

def main():
    rng=Random(674453)
    cuts=lifts=0
    for _ in range(180):
        h=rng.randint(2,4)
        sizes=[rng.randint(1,3) for j in range(h)]
        ids=[j for j,v in enumerate(sizes) for _ in range(v)]
        d=len(ids)
        # Compare actual original, filled graph, and deletion of purely local labels.
        global_n=rng.randint(1,5);reserve_n=rng.randint(1,4)
        global_ns=[tuple(i for i in range(d) if rng.random()<.5) or (rng.randrange(d),)
                   for _ in range(global_n)]
        reserves=[tuple(i for i in range(d) if ids[i]==rng_block) for rng_block in
                  (rng.randrange(h) for _ in range(reserve_n))]
        N=d+global_n+reserve_n
        filled={(i,j) for i in range(d) for j in range(i) if ids[i]==ids[j]}
        original=set()
        for k,L in enumerate(global_ns+reserves,d):
            original.update((i,k) for i in L)
            blocks={ids[i] for i in L}
            filled.update((i,k) for i in range(d) if ids[i] in blocks)
        for _ in range(27):
            X={v for v in range(d+global_n) if rng.random()<.45}
            assert comps(N,original,X)>=comps(N,filled,X)>=comps(d+global_n,filled-{e for e in filled if e[1]>=d+global_n},X)
            cuts+=1
    for _ in range(350):
        h=rng.randint(2,6)
        blocks=[];next_id=0
        for _ in range(h):
            s=rng.randint(1,5)
            blocks.append(tuple(range(next_id,next_id+s)))
            next_id+=s
        macro=[(j,(j+1)%h) for j in range(h)]
        ext=[(rng.choice(blocks[a]),rng.choice(blocks[b])) for a,b in macro]
        parity=[0]*next_id
        for a,b in ext:parity[a]^=1;parity[b]^=1
        answer=list(ext)
        for A in blocks:
            def tree():
                D=rng.sample(A,len(A))
                return [(D[j],D[rng.randrange(j)]) for j in range(1,len(D))]
            t1,t2=tree(),tree()
            for a,b in t1:parity[a]^=1;parity[b]^=1
            fix=parity_block(t2,{v:parity[v] for v in A})
            answer+=t1+fix
        counts=[0]*next_id
        for a,b in answer:counts[a]+=1;counts[b]+=1
        assert all(x>=2 and not(x%2) for x in counts)
        assert comps(next_id,answer,set())==1
        lifts+=1
    print(f"Checked {cuts} physical completion/deletion inequalities and {lifts} parity expansions.")

if __name__=="__main__":
    main()
