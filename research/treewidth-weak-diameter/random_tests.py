# Sanity test of the label coloring. Input: order v_1..v_n with S_i (earlier clique, |S_i|<=k) and edges into S_i.
import sys,random,time
from collections import deque
def bfs(adj,s,n):
    d=[-1]*n; d[s]=0; q=deque([s])
    while q:
        u=q.popleft()
        for v in adj[u]:
            if d[v]<0: d[v]=d[u]+1; q.append(v)
    return d
INF=10**9
def color(n,S,D):
    lab=[None]*n; col=[0]*n   # lab[i]: labels on bag(i)=S_i+{i} at node i
    for i in range(n):
        s=S[i]
        if not s: lab[i]={i:0}; col[i]=0; par=None; continue
        p=max(s); old={q:lab[p][q] for q in s}           # S_i is contained in bag(p)
        vals=sorted(set(old.values())); phi={vals[0]:vals[0]%2}
        for a,b in zip(vals,vals[1:]): phi[b]=phi[a]+(1 if (b-a)%2 else 2)
        new={q:phi[v] for q,v in old.items()}
        A=max(new.values())+1
        x=min([A]+[new[q]+(D[q][i] if D[q][i]>=0 else INF) for q in s])
        for q in s:                                        # invariants
            assert abs(x-new[q])<=(D[q][i] if D[q][i]>=0 else INF) and (new[q]-old[q])%2==0
        new[i]=x; lab[i]=new; col[i]=x%2
        assert 0<=min(new.values()) and max(new.values())<=2*len(s)
    return col
def check(n,S,E,k):
    adj=[[] for _ in range(n)]
    for u,v in E: adj[u].append(v); adj[v].append(u)
    D=[bfs(adj,s,n) for s in range(n)]
    c=color(n,S,D); seen=[0]*n; best=0; rad=0
    for s in range(n):
        if seen[s]: continue
        comp=[s]; seen[s]=1
        for u in comp:
            for v in adj[u]:
                if not seen[v] and c[v]==c[u]: seen[v]=1; comp.append(v)
        top=min(comp); bag=S[top]+[top]
        rad=max(rad,max(min(D[b][z] for b in bag if D[b][z]>=0) for z in comp))
        best=max(best,max(D[a][b] for a in comp for b in comp))
    assert rad<=max(2*k-1,0),(rad,k); assert best<=4*k*k+3*k-2,(best,k)
    return best,rad
def rand(n,k,p,mode,rng):
    S=[[]];E=[]
    for i in range(1,n):
        j=i-1 if mode=='path' and rng.random()<.97 else (max(0,i-1-int(rng.expovariate(.2))) if mode=='mix' else rng.randrange(i))
        b=S[j]+[j]
        if len(b)>k:
            b.sort(); drop=0 if rng.random()<.6 else rng.randrange(len(b)); b=b[:drop]+b[drop+1:]
        S.append(b); e=[q for q in b if rng.random()<p] or [rng.choice(b)]
        E+=[(q,i) for q in e]
    return S,E
def grid(k,m,tri,snake=False):
    idx={};S=[];E=[];o=[(c,r) for c in range(m) for r in (range(k) if not(snake and c%2) else range(k-1,-1,-1))]
    for t,(c,r) in enumerate(o):
        idx[c,r]=t; S.append(list(range(max(0,t-(2*k if snake else k+(1 if tri else 0))),t)))
        for d in [(-1,0),(0,-1),(0,1)]+([(-1,-1)] if tri else []):
            q=idx.get((c+d[0],r+d[1]))
            if q is not None: E.append((q,t))
    return S,E,max(map(len,S))
if __name__=='__main__':
    seed=int(sys.argv[1]); rng=random.Random(seed); t0=time.time(); rec={}; runs=0
    if seed==0:
        for k in range(2,15):
            for tri in (0,1):
                S,E,w=grid(k,max(20,3*k),tri); print('grid',k,'tri',tri,'width',w,'diam,rad',check(len(S),S,E,w),'bound',4*w*w+3*w-2)
    while time.time()-t0<40:
        k=rng.randint(1,9); n=rng.choice([60,120,250,400]); mode=rng.choice(['path','mix','tree']); p=rng.choice([.15,.3,.5,.9])
        S,E=rand(n,k,p,mode,rng); b,r=check(n,S,E,k); runs+=1
        if b>rec.get(k,(-1,))[0]: rec[k]=(b,r,mode,p,n)
    print('seed',seed,'runs',runs,{k:rec[k] for k in sorted(rec)})
