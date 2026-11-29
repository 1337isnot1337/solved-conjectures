"""Independently enumerate factors and grouped/spliced assignments."""
from collections import Counter
from itertools import product
from math import inf
from random import Random


def factor(choices, hubtypes, caps, edge_slot, rewards):
    edges, degrees = [], []
    def vertex(allowed):
        i=len(degrees)
        degrees.append(set(allowed))
        return i

    def edge(a,b,w=0):
        edges.append((a,b,w))

    cycles=[vertex([1]) for _ in choices]
    hubs=[]
    for k in hubtypes:
        hubs.append(vertex(range(0,len(choices)+2) if k=="D"
                           else [0,*range(2,len(choices)+2)]))
        if k=="U":
            s,z=vertex([1]),vertex([0,1])
            edge(hubs[-1],s)
            edge(s,z,2)
    slots=[vertex([0,1]) for _ in rewards]
    inputs=[]
    for cap,slot in zip(caps,edge_slot):
        a,b=vertex([cap]),vertex([cap])
        inputs.append(a)
        for _ in range(cap):
            t=vertex([0,2])
            edge(a,t)
            edge(b,t)
            edge(b,vertex([0,1]))
        if slot is not None:
            edge(b,slots[slot],rewards[slot])
    for i,row in enumerate(choices):
        for k,j in row:
            edge(cycles[i],(hubs if k=="h" else inputs)[j])
    return degrees,edges


def enumerate_factor(degs,edges):
    n=len(degs)
    used=[0]*n
    rem=[0]*n
    for a,b,_ in edges:
        rem[a]+=1
        rem[b]+=1
    if any(not any(k<=rem[i] for k in a) for i,a in enumerate(degs)):
        return -inf
    best=-inf

    def feasible(v):
        return any(used[v]<=k<=used[v]+rem[v] for k in degs[v])

    def visit(i,w):
        nonlocal best
        if i==len(edges):
            best=max(best,w)
            return
        a,b,c=edges[i]
        rem[a]-=1
        rem[b]-=1
        if feasible(a) and feasible(b):
            visit(i+1,w)
        used[a]+=1
        used[b]+=1
        if feasible(a) and feasible(b):
            visit(i+1,w+c)
        used[a]-=1
        used[b]-=1
        rem[a]+=1
        rem[b]+=1
    visit(0,0)
    return best


def direct(choices,hubtypes,caps,edge_slot,rewards):
    value=inf
    for marks in product(*choices):
        cnt=Counter(marks)
        if any(cnt["e",j]>cap for j,cap in enumerate(caps)):
            continue
        if any(k=="G" and cnt["h",i]==1 for i,k in enumerate(hubtypes)):
            continue
        paid=sum(k=="U" and cnt["h",i]==1 for i,k in enumerate(hubtypes))
        slots={s for j,s in enumerate(edge_slot) if cnt["e",j] and s is not None}
        value=min(value,len(choices)+2*paid-sum(rewards[s] for s in slots))
    return value


def compare(*args):
    c,h,_,_,_=args
    v=enumerate_factor(*factor(*args))
    out=len(c)+2*h.count("U")-v
    assert out==direct(*args)
    return out


def main():
    both=[("h",0),("e",0)]
    assert compare([both,[("h",0)]],["G"],[1],[0],[2])==2
    assert compare([both,both],["G"],[2],[0],[2])==0
    rng=Random(58317)
    finite=0
    for _ in range(2200):
        n=rng.randint(1,5)
        h=rng.choices("GDU",k=rng.randint(0,3))
        caps=rng.choices([1,2],k=rng.randint(0,3))
        rewards=rng.choices([1,2],k=rng.randint(0,2))
        es=rng.choices([None,*range(len(rewards))],k=len(caps))
        pool=[("h",i) for i in range(len(h))]+[("e",i) for i in range(len(caps))]
        opts=[rng.sample(pool,rng.randint(0,min(3,len(pool)))) for _ in range(n)]
        finite+=compare(opts,h,caps,es,rewards)<inf
    print(f"2,200 factor-versus-placement comparisons ({finite} feasible) and two forced cases")


if __name__=="__main__":
    main()
