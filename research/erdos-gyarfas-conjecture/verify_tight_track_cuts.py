"""Finite audit of positional cuts in two aligned tight-track fixtures."""
from collections import defaultdict
from itertools import combinations,pairwise,product


def replay(a,b,c,d,shared):
    old=list(range(min(a,c),max(b,d)+1))
    def route(start,end,name):
        return [start,*[(("s" if (t-1)//2 in shared else name),t)
                        for t in range(start+1,end)],end]
    g=defaultdict(set)
    ranks=lambda v: v if isinstance(v,int) else v[1]
    E=set()
    for p in (old,route(a,b,"p"),route(c,d,"q")):
        for u,v in pairwise(p):
            assert abs(ranks(u)-ranks(v))==1
            g[u].add(v)
            g[v].add(u)
            E.add(frozenset((u,v)))
    cut=defaultdict(int)
    for u,v in E:cut[min(ranks(u),ranks(v))]+=1
    assert max(cut.values())<=3
    assert all(len(xs)<=3 for xs in g.values())
    idx={v:i for i,v in enumerate(g)}
    cycles=0
    for s in g:
        walk=[s]
        used={s}
        def dfs(v):
            nonlocal cycles
            for w in g[v]:
                if w==s:
                    if len(walk)<3 or idx[walk[1]]>idx[walk[-1]]:continue
                    cycles+=1
                    lo,hi=min(map(ranks,walk)),max(map(ranks,walk))
                    assert lo%2==0 and hi%2==1
                    assert (len(walk)%4)==2 and len(walk)==2*(hi-lo)
                elif w not in used and idx[w]>idx[s]:
                    walk.append(w)
                    used.add(w)
                    dfs(w)
                    used.remove(w)
                    walk.pop()
        dfs(s)
    return cycles


def sharp():
    routes=[
        [0,"A1","A2","D3","D4","E5","E6",7],
        [-2,"U-1","V0","A1","A2","D3","D4","E5","E6",7],
        [-2,"U-1","V0","B1","B2","C3","C4",5],
        [2,"C3","C4",5],
    ]
    rank=lambda x:x if isinstance(x,int) else int(x[1:])
    g=defaultdict(set)
    E=set()
    for path in [list(range(-2,8)),*routes]:
        assert all(rank(v)==rank(u)+1 for u,v in pairwise(path))
        for u,v in pairwise(path):
            E.add(frozenset((u,v)))
            g[u].add(v)
            g[v].add(u)
    cuts=defaultdict(int)
    for u,v in E:
        cuts[min(rank(u),rank(v))]+=1
    assert max(cuts.values())==4 and max(map(len,g.values()))==3
    c=[0,"A1","V0","B1","B2","C3",2,1]
    assert len(c)==len(set(c))==8
    assert all(frozenset(e) in E for e in pairwise(c+c[:1]))
    print("Width-four fixture has a simple 8-cycle.")


def main():
    sharp()
    checks=cycles=0
    for a,c,b,d in product(range(0,10,2),range(0,10,2),range(3,16,2),range(3,16,2)):
        if b-a<3 or d-c<3: continue
        possible=list(range(max(a,c)//2,(min(b,d)-1)//2))
        for k in range(len(possible)+1):
            for chosen in combinations(possible,k):
                if a==c and a//2 not in chosen:continue
                if b==d and (b-3)//2 not in chosen:continue
                cycles+=replay(a,b,c,d,set(chosen))
                checks+=1
    print(f"Checked {checks} unbounded-proof fixtures, with {cycles} simple cycles all of length 2 mod 4.")


if __name__=="__main__":
    main()
