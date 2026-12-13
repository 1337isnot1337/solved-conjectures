"""Audit the weighted prism formula with independent physical graph cycles."""
from collections import defaultdict
from itertools import combinations,pairwise
from random import Random


def path(x,y,L,label):
    assert L>=1
    return [x,*[(label,j) for j in range(L-1)],y]


def physical(m,c,d,u,v,yu,yv):
    D=2*m+1
    L=lambda j:("L",j)
    R=lambda j:("R",j)
    P=[0]+[z for j in range(1,m+1) for z in (R(j),L(j))]+[D]
    Q1=path(d,R(v),d-yv,"Q-first")
    Q2=path(L(v),R(u),yv-1-yu,"Q-middle")
    Q3=path(L(u),c,yu-1-c,"Q-last")
    Q=Q1+[L(v)]+Q2[1:]+[L(u)]+Q3[1:]
    g=defaultdict(set)
    for P0 in (list(range(D+1)),P,Q):
        assert len(P0)==len(set(P0))
        for a,b in pairwise(P0):
            g[a].add(b)
            g[b].add(a)
    assert max(map(len,g.values()))==3
    return g


def cycle_lengths(g):
    key={v:i for i,v in enumerate(g)}
    lengths=[]
    for s in g:
        p=[s]
        seen={s}
        def dfs(v):
            for z in g[v]:
                if z==s:
                    if len(p)>=3 and key[p[1]]<key[p[-1]]: lengths.append(len(p))
                elif key[z]>key[s] and z not in seen:
                    p.append(z)
                    seen.add(z)
                    dfs(z)
                    seen.remove(z)
                    p.pop()
        dfs(s)
    return sorted(lengths)


def weighted(m,c,d,u,v,yu,yv):
    D=2*m+1
    w=(d-c,2*D-d-2*v,1,2*(v-u)-1,1,2*u+c-1)
    W={frozenset((i,(i+1)%6)):x for i,x in enumerate(w)}
    W[frozenset((0,4))]=yu-1-c
    W[frozenset((1,3))]=d-yv
    W[frozenset((2,5))]=yv-1-yu
    t=(0,4,5);s=(1,3,2)
    def edge(a,b):return W[frozenset((a,b))]
    def cost(a,i,j):
        k=3-i-j
        return (edge(a[i],a[j]),edge(a[i],a[k])+edge(a[k],a[j]))
    out=[sum(edge(a[i],a[(i+1)%3]) for i in range(3)) for a in (t,s)]
    for i,j in combinations(range(3),2):
        add=edge(t[i],s[i])+edge(t[j],s[j])
        out.extend(add+x+y for x in cost(t,i,j) for y in cost(s,i,j))
    return sorted(out)


def check(m,c,d,u,v,yu,yv):
    C=cycle_lengths(physical(m,c,d,u,v,yu,yv))
    assert C==weighted(m,c,d,u,v,yu,yv) and len(C)==14
    return C


def main():
    small=[];five=0
    for c in (1,3,5):
        d=c+5
        for u,v in combinations(range(1,6),2):
            if 2*u<d-6 or 2*v>d+2: continue
            S=check(5,c,d,u,v,d-3,d-1)
            if all(L&(L-1) for L in S):
                small.append((c,d,u,v))
            five+=1
    assert small==[(3,8,1,5)]
    rng=Random(64);n=0
    for _ in range(1800):
        m=rng.randrange(5,23)
        D=2*m+1
        c=rng.randrange(1,D-5,2)
        d=rng.randrange(c+5,D,2)
        yu,yv=sorted(rng.sample(list(range(c+2,d,2)),2))
        u,v=sorted(rng.sample(list(range(1,m+1)),2))
        check(m,c,d,u,v,yu,yv)
        n+=1
    print(f"Verified {five} length-eleven supported pairs and {n} exact weighted prism spectra.")


if __name__=="__main__":
    main()
