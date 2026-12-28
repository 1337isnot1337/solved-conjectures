"""Exhaustive small checks for the two finite steps (stdlib + networkx atlas).
A: r=3,4, every graph H on <=7 vertices with chi(H)=r that is NOT r-near-acyclic
   has no copy in the host using <=2 vertices of W (each W vertex used once).
   Also reports how many r-near-acyclic H do embed (the test is not vacuous).
B: T = path v_0..v_29, phi(v_i)=i mod 5: no S' makes the gadget graph near-acyclic.

Run with exactly one argument: 3 or 4 (part A for that r) or b (part B). Every result is compared
with the expected value. A mismatch prints FAILED and gives exit status 1, also under python -O."""
import itertools, sys, time
import networkx as nx
from networkx.generators.atlas import graph_atlas_g

def need(ok,what):
    if not ok: sys.exit("FAILED: "+what)

def colourable(G,k):
    vs=sorted(G,key=lambda v:-G.degree(v)); col={}
    def go(i):
        if i==len(vs): return True
        used={col[w] for w in G[vs[i]] if w in col}
        for c in range(min(k,(max(col.values())+2) if col else 1)):
            if c not in used:
                col[vs[i]]=c
                if go(i+1): return True
                del col[vs[i]]
        return False
    return go(0)
def chi(G):
    k=1
    while not colourable(G,k): k+=1
    return k
def indep_sets(G):
    vs=list(G)
    for m in range(1<<len(vs)):
        S=[vs[i] for i in range(len(vs)) if m>>i&1]
        if not any(G.has_edge(a,b) for a,b in itertools.combinations(S,2)): yield S
def near_acyclic(G):
    if chi(G)!=3: return False
    for S in indep_sets(G):
        F=G.subgraph([v for v in G if v not in S])
        if F.number_of_nodes() and not nx.is_forest(F): continue
        ok=True; comp={}
        for c in nx.connected_components(F):
            r=min(c); d=nx.single_source_shortest_path_length(F,r)
            for v in c: comp[v]=(r,d[v]%2)
        # an odd cycle meeting S exactly once at s = two nbrs of s, same tree, opposite parity
        for s in S:
            seen={}
            for w in G[s]:
                r,p=comp[w]
                if seen.setdefault(r,p)!=p: ok=False
        if ok: return True
    return False
def r_near_acyclic(G,r):
    if r==3: return near_acyclic(G)
    return any(r_near_acyclic(G.subgraph([v for v in G if v not in S]),r-1) for S in indep_sets(G))
def host(r):
    """template adjacency; D classes are blown up, W classes hold single vertices"""
    I=[('I',j) for j in range(r-3)]; V=[('V',i) for i in (1,2,3)]
    U=[('U',j) for j in range(r-3)]; W=[('W',i) for i in (1,2,3)]
    A=set()
    def e(a,b): A.add((a,b)); A.add((b,a))
    for a in I:
        for b in I+V:
            if a!=b: e(a,b)
    e(V[0],V[1]); e(V[1],V[2])
    for a,b in itertools.combinations(U+W,2): e(a,b)
    for u in U:
        for d in I+V:
            if d!=('I',u[1]): e(u,d)
    for w in W:
        for i in I: e(w,i)
        e(w,('V',w[1]))
    return I+V,U+W,A
def embeds(H,r,limit=2):
    D,W,A=host(r); vs=sorted(H,key=lambda v:-H.degree(v)); f={}
    def go(i,k):
        if i==len(vs): return True
        v=vs[i]
        for t in D+(W if k<limit else []):
            if all((t,f[w]) in A for w in H[v] if w in f):
                f[v]=t
                if go(i+1,k+(t in W)): return True
                del f[v]
        return False
    return go(0,0)
def survivors(cons,n):
    """independent sets S of the path 0..n-1, as bit masks, that meet no triple of cons exactly once"""
    by=[[] for _ in range(n)]
    for A in cons: by[max(A)].append(A)
    sols=[]
    def go(i,S):
        if i==n: sols.append(S); return
        for b in (0,1):
            if b and i and S>>(i-1)&1: continue
            T=S|b<<i
            if all(sum(T>>x&1 for x in A)!=1 for A in by[i]): go(i+1,T)
    go(0,0)
    return sols
if len(sys.argv)!=2 or sys.argv[1] not in ('3','4','b'):
    print("usage: check_small.py 3|4|b",file=sys.stderr); sys.exit(2)
t0=time.time(); part=sys.argv[1]
if part in ('3','4'):
    r=int(part); n=bad=emb=non=0
    for H in graph_atlas_g():
        if H.number_of_nodes()<r or chi(H)!=r: continue
        n+=1; na=r_near_acyclic(H,r); e=embeds(H,r)
        if na: emb+=e
        else: non+=1; bad+=e
    print(f"r={r}: chi=r graphs {n}; not near-acyclic {non}, of these embedding with <=2 W-vertices: {bad}; near-acyclic {n-non}, embedding {emb}; {time.time()-t0:.1f}s")
    need(bad==0,"a graph that is not near-acyclic embeds with at most two W-vertices")
    need((n,non,emb)=={3:(683,660,23),4:(354,336,18)}[r],"unexpected counts")
    # degree check in units of n/(2r-3)
    D,W,A=host(r); size={d:(2 if d[0]=='I' else 1) for d in D}
    low=min(sum(size[d] for d in D if (x,d) in A) for x in D+W)
    print("  min degree into D:",low,"of",2*r-3,"want",2*r-5)
    need(sum(size.values())==2*r-3 and low==2*r-5,"unexpected minimum degree")
    # negative control: K_r is not near-acyclic, and the bound of two W-vertices is what excludes it
    K=nx.complete_graph(r)
    need(not r_near_acyclic(K,r) and not embeds(K,r) and embeds(K,r,3),"negative control")
else:
    n=30; phi=[i%5 for i in range(n)]
    tri=[[A for A in itertools.combinations([i for i in range(n) if phi[i] in((c-1)%5,(c+1)%5)],3) if len({x%2 for x in A})==2] for c in range(5)]
    cons=sum(tri,[]); sols=survivors(cons,n)
    print(f"gadget: triples {len(cons)}, twins {2*len(cons)}, vertices {n+2*len(cons)}; surviving independent S'∩T: {sols} (0 = empty set, excluded by the odd cycle through one twin); {time.time()-t0:.1f}s")
    need(len(cons)==900,"unexpected number of triples")
    need(sols==[0],"a nonempty independent set survives")
    # negative control: the triples of a single class do not exclude all nonempty sets
    need(len(survivors(tri[0],n))>1,"negative control")
print("OK")
