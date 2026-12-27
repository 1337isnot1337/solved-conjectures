"""Finite check of Lemma 1: kernels of a subdigraph of a subdivision of an acyclic
digraph correspond to fixed points of the signed conjunctive network on the
original vertices. Exhaustive over 0/1 assignments, random small digraphs."""
import random,itertools,sys
random.seed(12)
def kernels(V,out):
    # brute force: K independent and absorbing
    V=list(V); res=set()
    for bits in itertools.product((0,1),repeat=len(V)):
        x=dict(zip(V,bits))
        if all(x[v]==int(not any(x[w] for w in out[v])) for v in V): res.add(frozenset(v for v in V if x[v]))
    return res
trials=bad=nontriv=0
while trials<4000:
    n=random.randint(1,4); arcs=[(i,j) for i in range(n) for j in range(n) if i!=j and random.random()<.45]
    paths={}; V=set(range(n)); A=[]
    for e in arcs:
        l=random.randint(1,3); p=[e[0]]+[(e,t) for t in range(1,l)]+[e[1]]
        paths[e]=p; V|=set(p); A+=list(zip(p,p[1:]))
    if len(V)>11: continue
    trials+=1
    VD={v for v in V if random.random()<.88}; AD={a for a in A if a[0] in VD and a[1] in VD and random.random()<.88}
    out={v:[b for a,b in AD if a==v] for v in VD}
    K=kernels(VD,out)
    pos={v:set() for v in range(n)}; neg={v:set() for v in range(n)}; zero=set()
    for (v,w),p in paths.items():
        if v not in VD or (p[0],p[1]) not in AD: continue
        m=1
        while m<len(p)-1 and (p[m],p[m+1]) in AD: m+=1
        if m==len(p)-1: (neg if m%2 else pos)[v].add(w)
        elif m%2: zero.add(v)
    fp=set()
    for bits in itertools.product((0,1),repeat=n):
        x=list(bits)
        if all(x[v]==(0 if v not in VD or v in zero else int(all(x[w] for w in pos[v]) and not any(x[w] for w in neg[v]))) for v in range(n)):
            fp.add(frozenset(v for v in range(n) if x[v]))
    tr=[frozenset(v for v in k if isinstance(v,int)) for k in K]
    if len(set(tr))!=len(tr) or set(tr)!=fp: bad+=1
    nontriv+= len(fp)!=1
print("trials",trials,"mismatches",bad,"cases with 0 or >1 kernels",nontriv)
sys.exit(bad>0)
