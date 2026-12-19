"""Finite width and cut checks for disjoint cross-receiver gadgets."""
from collections import Counter
from random import Random

def main():
    rng=Random(45387)
    width=cuts=0
    for _ in range(420):
        n=rng.randint(2,7)
        gadgets=[tuple(rng.randrange(n) for _ in range(rng.randint(1,18))) for j in range(rng.randint(1,8))]
        off=[]
        for i,G in enumerate(gadgets):
            cells=Counter(G)
            W=min(len(G),2*(len(G)-max(cells.values())))
            off.append(W)
            for _ in range(4):
                P=[rng.randrange(n) for j in range(n)]
                bins=Counter(P[v] for v in G)
                assert sum(min(a,len(G)-a) for a in bins.values())<=W
                width+=1
        for _ in range(13):
            P=[rng.randrange(n) for _ in range(n)]
            J=rng.randrange(n)
            V={}
            E=[]
            deleted=set()
            for g,G in enumerate(gadgets):
                inside=[(g,i) for i,v in enumerate(G) if P[v]==J]
                outside=[(g,i) for i,v in enumerate(G) if P[v]!=J]
                portids=inside+outside
                for i,v in enumerate(G):V[g,i]=v
                E+= [(a,b) for a in inside for b in outside if V[a]!=V[b]]
                deleted.update(inside if len(inside)<=len(outside) else outside)
            assert all(a in deleted or b in deleted for a,b in E)
            assert len(deleted)==sum(min(sum(P[v]==J for v in G),sum(P[v]!=J for v in G)) for G in gadgets)
            cuts+=1
    print(f"Checked {width} exact effective-width inequalities and {cuts} literal gadget-boundary covers.")

if __name__=="__main__":
    main()
