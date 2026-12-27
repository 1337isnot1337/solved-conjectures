# Random cubic configuration multigraph: counts simple cycles of length L and ordered pairs by the number t of common paths.
# Prints for each t the mean over 6 graphs next to the bound of Lemma 2.1. Not a part of the proof.
import random, sys, time
from collections import defaultdict
def run(n,L,seed):
    rnd=random.Random(seed); h=list(range(3*n)); rnd.shuffle(h); mate=[0]*(3*n)
    for i in range(0,3*n,2): mate[h[i]]=h[i+1]; mate[h[i+1]]=h[i]
    cyc=[]
    for s in range(n):
        for o in range(3):
            stack=[(3*s+o,(s,),(min(3*s+o,mate[3*s+o]),))]
            while stack:
                out,vs,es=stack.pop(); inn=mate[out]; v=inn//3
                if v==s:
                    if len(vs)==L and inn>3*s+o: cyc.append((frozenset(vs),frozenset(es)))
                    continue
                if v<s or v in vs or len(vs)==L: continue
                for k in range(3):
                    x=3*v+k
                    if x!=inn: stack.append((x,vs+(v,),es+(min(x,mate[x]),)))
    byv=defaultdict(list)
    for i,(vs,_) in enumerate(cyc):
        for v in vs: byv[v].append(i)
    W=defaultdict(int)
    for i,(vs,es) in enumerate(cyc):
        nb=set()
        for v in vs: nb.update(byv[v])
        for j in nb:
            if j<i:
                a=len(vs&cyc[j][0]); b=len(es&cyc[j][1]); W[a-b]+=2
    return len(cyc),dict(W)
for n,L in ((200,9),(400,10),(800,11)):
    X=0; T=defaultdict(int); R=6; t0=time.time()
    for sd in range(R):
        x,w=run(n,L,sd); X+=x/R
        for k,v in w.items(): T[k]+=v/R
    mu=2**L/(2*L)
    print(n,L,'mean X %.1f, 2^L/2L %.1f'%(X,mu),{t:(round(v,1),round(6*mu*mu/L*(L**3/(3*n))**t,1)) for t,v in sorted(T.items())},'%.1fs'%(time.time()-t0))
