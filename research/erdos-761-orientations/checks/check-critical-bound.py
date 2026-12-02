from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod
import random


def dag(n, arcs, mask):
    reached = [0]*n
    for x,y in arcs:
        if mask>>x&1 and mask>>y&1:
            reached[x] |= 1<<y
    for k in range(n):
        for x in range(n):
            if reached[x]>>k&1:
                reached[x] |= reached[k]
    return all(not (reached[x]>>x&1) for x in range(n))


def verify(n,edges):
    full=(1<<n)-1
    masks=range(full+1)
    counts=Counter()
    for bits in product((0,1),repeat=len(edges)):
        arcs=[(v,u) if k else (u,v) for (u,v),k in zip(edges,bits)]
        legal={a for a in masks if dag(n,arcs,a)}
        counts.update(a for a in legal if full^a in legal and
                      all(a|1<<v not in legal for v in range(n) if not a>>v&1))
    for a in masks:
        inside={u for u in range(n) if a>>u&1}
        outside=set(range(n))-inside
        edgeset=set(edges)
        def adjacent(u,v):
            return tuple(sorted((u,v))) in edgeset
        components=[]
        todo=set(inside)
        while todo:
            part={todo.pop()}
            while new:=(todo & {v for u in part for v in todo if adjacent(u,v)}):
                part.update(new); todo-=new
            components.append(part)
        bound=Fraction(1)
        for b in outside:
            nums=[sum(adjacent(u,b) for u in part) for part in components]
            r=sum(v for v in nums if v>=2)
            bound*=1-Fraction(2,2**r) if r else 0
        used=set()
        for side in (inside,outside):
            for ell in range(3,len(side)+1):
                for perm in permutations(side,ell):
                    cyc={tuple(sorted((perm[i],perm[(i+1)%ell]))) for i in range(ell)}
                    if cyc<=edgeset and not cyc & used:
                        used|=cyc;bound*=1-Fraction(2,2**ell)
        assert Fraction(counts[a],2**len(edges))<=bound,(n,edges,a)
    return len(masks)


rng=random.Random(761)
checks=graphs=0
for n in range(1,6):
    choices=list(combinations(range(n),2))
    graphs_to_use=range(1<<len(choices)) if n<5 else [0,(1<<len(choices))-1,*rng.sample(range(1,2**len(choices)-1),24)]
    for mask in graphs_to_use:
        checks+=verify(n,[e for i,e in enumerate(choices) if mask>>i&1]);graphs+=1
print(f'{checks} ordered partitions on {graphs} labelled graphs passed the exact packing-and-crossing probability upper bound.')
