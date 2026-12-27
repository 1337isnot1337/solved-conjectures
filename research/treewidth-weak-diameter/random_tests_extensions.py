# (A) weighted graphs, scale r=1: labels real, residue mod 4, gaps >=7 reduced by multiples of 4 into [3,7), fresh = max+3.
# (B) k-dominated tree decompositions, integer labels, gaps reduced to 1 or 2.
import os,sys,random,time,heapq
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import random_tests as T
def dij(adj,s,n):
    d=[1e18]*n; d[s]=0; h=[(0,s)]
    while h:
        a,u=heapq.heappop(h)
        if a>d[u]: continue
        for v,w in adj[u]:
            if a+w<d[v]-1e-12: d[v]=a+w; heapq.heappush(h,(a+w,v))
    return d
def weighted(n,k,rng):
    S,E=T.rand(n,k,rng.choice([.3,.6,.9]),rng.choice(['path','mix','tree']),rng)
    N=8; adj=[[] for _ in range(n)]
    for u,v in E:
        w=rng.randint(1,N//2)/N                      # exact dyadic lengths <= 1/2
        adj[u].append((v,w)); adj[v].append((u,w))
    D=[dij(adj,s,n) for s in range(n)]; lab=[None]*n; col=[0]*n
    for i in range(n):
        s=S[i]
        if not s: lab[i]={i:0.}; continue
        p=max(s); old={q:lab[p][q] for q in s}; vals=sorted(set(old.values())); phi={vals[0]:vals[0]%4}
        for a,b in zip(vals,vals[1:]):
            g=b-a
            while g>=7: g-=4
            phi[b]=phi[a]+g
        new={q:phi[v] for q,v in old.items()}; x=min([max(new.values())+3]+[new[q]+D[q][i] for q in s])
        for q in s: assert abs(x-new[q])<=D[q][i]
        new[i]=x; lab[i]=new; col[i]=int(x%4>=2)
    seen=[0]*n; best=rad=0
    for s in range(n):
        if seen[s]: continue
        comp=[s]; seen[s]=1
        for u in comp:
            for v in range(n):
                if not seen[v] and col[v]==col[u] and D[u][v]<=1: seen[v]=1; comp.append(v)
        best=max(best,max(D[a][b] for a in comp for b in comp))
    assert best<=14*k*k+13*k,(best,k); return best
def dominated(k,m,rng):
    # path or tree of bags; each bag = union of k stars-ish balls; consecutive bags share a random part
    order=[];bags=[];n=0;E=set();vb=[]
    for t in range(m):
        par=None if t==0 else (t-1 if rng.random()<.8 else rng.randrange(t))
        keep=[] if par is None else [v for v in bags[par] if rng.random()<rng.choice([.3,.6,.9])]
        doms=[v for v in keep if rng.random()<.5][:k]; B=list(keep)
        while len(doms)<k: doms.append(n); B.append(n); order.append((n,t,par)); n+=1
        for _ in range(rng.randint(0,2*k)): B.append(n); order.append((n,t,par)); n+=1
        ds=set(doms)
        for v in B:
            if v not in ds: E.add((min(v,(c:=rng.choice(doms))),max(v,c)))
        for _ in range(rng.randint(0,3)):
            a,b=rng.choice(B),rng.choice(B)
            if a!=b: E.add((min(a,b),max(a,b)))
        bags.append(B)
    S=[]; full=[set(b) for b in bags]
    pos={v:t for v,t,_ in order}
    for v,t,par in order: S.append([u for u in bags[t] if u<v])
    return n,S,E,k
def dom_check(k,rng):
    n,S,E,k=dominated(k,rng.randint(5,40),rng); adj=[[] for _ in range(n)]
    for u,v in E: adj[u].append(v); adj[v].append(u)
    D=[T.bfs(adj,s,n) for s in range(n)]
    lab=[None]*n; col=[0]*n
    for i in range(n):
        s=S[i]
        if not s: lab[i]={i:0}; continue
        # S_i must lie in one earlier bag set: find node whose label map covers S_i
        p=max(s); L=lab[p]
        if not all(q in L for q in s):
            p=next(j for j in range(i-1,-1,-1) if all(q in lab[j] for q in s)); L=lab[p]
        old={q:L[q] for q in s}; vals=sorted(set(old.values())); phi={vals[0]:vals[0]%2}
        for a,b in zip(vals,vals[1:]): phi[b]=phi[a]+(1 if (b-a)%2 else 2)
        new={q:phi[v] for q,v in old.items()}
        x=min([max(new.values())+1]+[new[q]+(D[q][i] if D[q][i]>=0 else 10**9) for q in s]); new[i]=x; lab[i]=new; col[i]=x%2
        assert max(new.values())-min(new.values())<=4*k-1
    seen=[0]*n;best=0
    for s in range(n):
        if seen[s]: continue
        comp=[s];seen[s]=1
        for u in comp:
            for v in adj[u]:
                if not seen[v] and col[v]==col[u]: seen[v]=1; comp.append(v)
        best=max(best,max(D[a][b] for a in comp for b in comp))
    assert best<=8*k*k+k-1,(best,k); return best
rng=random.Random(int(sys.argv[1])); t0=time.time(); A={};B={};ra=rb=0
while time.time()-t0<35:
    k=rng.randint(1,8); b=weighted(rng.choice([60,120,250]),k,rng); A[k]=max(A.get(k,0),b); ra+=1
    for _ in range(3): k=rng.randint(1,5); b=dom_check(k,rng); B[k]=max(B.get(k,0),b); rb+=1
print('weighted runs',ra,dict(sorted(A.items())),'dominated runs',rb,dict(sorted(B.items())))
