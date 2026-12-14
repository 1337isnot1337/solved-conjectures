"""Exact adjacency-charge and split-receiver path-cover checks."""
from random import Random

def main():
    rng=Random(76451)
    charge_trials=pairs=accepted=0
    for _ in range(1200):
        n=rng.randint(3,7)
        direct=[tuple(rng.sample(range(n),2)) for _ in range(rng.randint(0,17))]
        small=[tuple(rng.sample(range(n),rng.choice((1,2,3)))) for _ in range(rng.randint(0,23))]
        P=[rng.randrange(n) for _ in range(n)]
        parts=set(P);p=len(parts)
        if p<3:continue
        x=sum(P[a]!=P[b] for a,b in direct)
        y=sum(len({P[a] for a in e})>1 for e in small)
        X=[sum((P[a]==j)!=(P[b]==j) for a,b in direct) for j in parts]
        Y=[sum(any(P[a]==j for a in e) and any(P[a]!=j for a in e) for e in small) for j in parts]
        assert sum(X)==2*x and sum(Y)<=3*y
        if all(a+b>=6 or a>=4 for a,b in zip(X,Y)):
            assert x+y>=2*p
            accepted+=1
        charge_trials+=1
    for _ in range(500):
        m=rng.randint(2,25)
        b=rng.randint(1,m//2)
        u=rng.randint(0,m-b)
        perm=rng.sample(range(m),m)
        matching=list(zip(perm[:2*b:2],perm[1:2*b:2]))
        paths=[list(a) for a in matching]
        paths[0][1:1]=perm[2*b:]
        slots=[(i,j) for i,P in enumerate(paths) for j in range(len(P)-1)]
        use=dict(zip(rng.sample(slots,u),range(m,m+u)))
        lifted=[]
        for i,P in enumerate(paths):
            Q=[]
            for j,a in enumerate(P):
                Q.append(a)
                if (i,j) in use:Q.append(use[i,j])
            lifted.append(Q)
        assert sorted(a for Q in lifted for a in Q)==list(range(m+u))
        assert all(not (a>=m and b>=m) for Q in lifted for a,b in zip(Q,Q[1:]))
        assert [(Q[0],Q[-1]) for Q in lifted]==matching
        pairs+=1
    print(f"Checked {charge_trials} labelled partition charge cases ({accepted} satisfy the cut premises) and {pairs} prescribed split-receiver covers.")

if __name__=="__main__":
    main()
