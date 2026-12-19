"""Literal small trees under bounded physical-port overlap."""
from itertools import combinations
from random import Random

def tree(E):
    return len(E)==2 and len(set(v for e in E for v in e))==3

def main():
    rng=Random(97831)
    count=overlap3=0
    for _ in range(250):
        ell=rng.choice((2,3))
        k=8*(ell-1)
        E=[]
        for _ in range(k):
            a,b,c=rng.sample(range(3),3)
            E.extend(((a,b),(b,c)))
        port={}
        for v in range(3):
            incid=[i for i,e in enumerate(E) if v in e]
            rng.shuffle(incid)
            for k0,i in enumerate(incid):port[i,v]=(v,k0//ell)
        P=[{port[i,v] for v in E[i]} for i in range(len(E))]
        assert max(sum(bool(A&B) for B in P)-1 for A in P)<=2*(ell-1)
        ok=False
        for F in combinations(range(len(E)),4):
            if len(set.union(*(P[i] for i in F)))!=8:continue
            a,b,c,d=F
            if any(tree((E[a],E[j])) and tree(tuple(E[i] for i in F if i not in (a,j))) for j in (b,c,d)):
                ok=True
                break
        assert ok
        count+=1
        overlap3+=ell==3
    print(f"Checked {count} literal two-tree extractions with distinct ports ({overlap3} with overlap three).")

if __name__=="__main__":
    main()
