# Independent small tests of Lemmas 1, 4 and 6 of pub/PROOF.md.
import random, itertools, math, cmath, sys
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def comb3(m): return (m+2)*(m+1)*m//6
# Lemma 4: random directed paths of T_{d,kappa}, ends in X_xi
def unit(d):
    v=[complex(random.gauss(0,1),random.gauss(0,1)) for _ in range(d)]
    n=math.sqrt(sum(abs(a)**2 for a in v)); return [a/n for a in v]
def test4(p,d,kappa,trials):
    z=cmath.exp(2j*math.pi/p); hit=bad=ctrl=0
    def dist(w):
        best=9
        for j in range(p):
            u=w*z**(-j)
            best=min(best, abs(u.imag) if u.real>=0 else abs(u))
        return best
    def sector(w): return int((cmath.phase(w)%(2*math.pi))/(2*math.pi/p))%p
    for _ in range(trials):
        l=random.randint(1,3*p); xi=unit(d); x=unit(d)
        s=sorted(random.uniform(0,kappa) for _ in range(l+1)); P=[(x,s[0])]
        for i in range(l):
            r=s[i+1]-s[i]
            # step near the extreme allowed length, projected back to the sphere
            dirn=unit(d); t=r*random.uniform(0.5,1)
            while True:
                y=[z*a+t*b for a,b in zip(x,dirn)]
                n=math.sqrt(sum(abs(a)**2 for a in y)); y=[a/n for a in y]
                if math.sqrt(sum(abs(a-z*b)**2 for a,b in zip(y,x)))<=r: break
                t*=0.8
            x=y; P.append((x,s[i+1]))
        f=lambda x:sum(a*b.conjugate() for a,b in zip(x,xi))
        inX=lambda q: sector(f(q[0]))==0 and dist(f(q[0]))>q[1]
        weak=lambda q: sector(f(q[0]))==0
        if inX(P[0]) and inX(P[-1]):
            hit+=1; bad+= l%p!=0
        if weak(P[0]) and weak(P[-1]) and l%p: ctrl+=1
    return hit,bad,ctrl
for p,d,ka in ((2,2,.6),(3,1,.6),(3,2,.5),(3,4,.3),(5,2,.3),(7,2,.2)):
    print('L4 p,d,kappa',p,d,ka,'(both ends in X, violations, violations without the margin):',test4(p,d,ka,30000))
# Lemma 6 with small hypergraphs, and Lemma 1 on random unique-path digraphs
def paths_unique(n,arcs):
    out=[[] for _ in range(n)]
    for a,b in arcs: out[a].append(b)
    D={}
    for s in range(n):
        st=[(s,0)]
        while st:
            v,l=st.pop()
            for w in out[v]:
                if (s,w) in D: return None
                D[s,w]=l+1; st.append((w,l+1))
    return D
def chrom(V,adj,limit=12):
    V=sorted(V,key=lambda v:-len(adj[v]&set(V)))
    for k in range(1,limit):
        col={}
        def go(i):
            if i==len(V): return True
            v=V[i]; used={col[u] for u in adj[v] if u in col}; m=max(col.values(),default=-1)
            for c in range(min(k,m+2)):
                if c not in used:
                    col[v]=c
                    if go(i+1): return True
                    del col[v]
            return False
        if go(0): return k
def omega(V,adj):
    best=0
    def go(c,P):
        nonlocal best
        best=max(best,c)
        for v in list(P): go(c+1,P&adj[v]&{w for w in P if w>v})
    go(0,set(V)); return best
worst={}
for p in (2,3,5):
    for _ in range(400):
        n=random.randint(6,16); arcs=[]
        cand=[(i,j) for i in range(n) for j in range(i+1,n)]; random.shuffle(cand)
        for a in cand:
            if paths_unique(n,arcs+[a]) is not None: arcs.append(a)
        D=paths_unique(n,arcs); adj={v:set() for v in range(n)}
        for (a,b),l in D.items():
            if l%p: adj[a].add(b); adj[b].add(a)
        assert omega(range(n),adj)<=p
        for _ in range(6):
            V=[v for v in range(n) if random.random()<.8]
            if not V: continue
            m=omega(V,adj); c=chrom(V,adj)
            if m<p: assert c<=comb3(m); worst[p,m]=max(worst.get((p,m),0),c)
print('L1 ok; largest chi seen by (p, omega):',worst)
def lift(nT,arcsT,k):
    # partite construction with lines of [m]^N, N minimal such that every k-coloring of [m]^N has a mono line (k=2, m=2: N=2)
    P=[]; pi=[]
    for a,b in arcsT:
        i=len(pi); pi+= [a,b]; P.append((i,i+1))
    for j in range(nT):
        F=[v for v in range(len(pi)) if pi[v]==j]; m=len(F)
        if m<2: continue
        N=lineN[m,k]; pts=list(itertools.product(range(m),repeat=N)); idx={q:i for i,q in enumerate(pts)}
        npi=[j]*len(pts); nP=set();
        for t in itertools.product(list(range(m))+['*'],repeat=N):
            if '*' not in t: continue
            mp={}
            for r,v in enumerate(F): mp[v]=idx[tuple(r if q=='*' else q for q in t)]
            for v in range(len(pi)):
                if pi[v]!=j: mp[v]=len(npi); npi.append(pi[v])
            for a,b in P: nP.add((mp[a],mp[b]))
        pi=npi; P=sorted(nP)
    return pi,P
lineN={(2,1):1,(3,1):1,(4,1):1,(2,2):2}
# transitive triangle (chi=3), k=2, every fiber of P_0 has 2 points; later fibers grow, so only the first step uses k=2 Hales-Jewett; use N=2 for all sizes to test unique paths
for m in range(2,40): lineN.setdefault((m,2),1 if m>6 else 2)
for T in ((3,[(0,1),(1,2),(0,2)]),(4,[(0,1),(1,2),(2,3),(0,2),(1,3),(0,3)][:5])):
    pi,P=lift(*T,2); D=paths_unique(len(pi),P)
    print('L6 T with',len(T[1]),'arcs: lifted to',len(pi),'vertices',len(P),'arcs; unique paths:',D is not None, '; arcs over T:',all((pi[a],pi[b]) in T[1] for a,b in P))
