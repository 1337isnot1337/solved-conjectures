from itertools import combinations
from collections import Counter
def adjof(edges):
    adj={}
    for a,b in edges:
        if b in adj.get(a,()):return None
        adj.setdefault(a,set()).add(b);adj.setdefault(b,set()).add(a)
    return adj
def witness(adj):
    def go(v,p):
        for w in sorted(adj[v]):
            if w==p[0] and len(p) in (4,8,16):return p
            if w>p[0] and w not in p and len(p)<16:
                q=go(w,p+[w])
                if q:return q
    for a in sorted(adj):
        p=go(a,[a])
        if p:return p
    return None

def data(adj,sites):
    def pm(xs):
        if not xs:return True
        a=min(xs)
        return any(pm(xs-{a,b}) for b in adj[a]&xs)
    results={}
    for a,b in combinations(dict.fromkeys(sites),2):
        ret={}
        def visit(x,p):
            if x==b:
                n=len(p)-1
                ret[n]=ret.get(n,False) or pm(set(adj)-set(p))
                return
            for y in adj[x]-set(p):visit(y,p+[y])
        visit(a,[a])
        results[a+b]=sorted(ret.items())
    return results


def normalized_labels(ret,sites):
  labels={sites[0]:0}
  for e,opts in ret.items():
    residues={l%4 for l,b in opts if b}
    assert len(residues)==1,(e,opts)
    k=residues.pop()//2
    a,b=list(e) if len(e)==2 else (None,None)
    if a is None:continue
    if a in labels:labels[b]=labels[a]^k
    elif b in labels:labels[a]=labels[b]^k
  return ''.join(str(labels[x]) for x in sites)
def options(port,ret,mark):
 for a,b in combinations(dict.fromkeys(port),2):
  key=next(k for k in ret if set(k)=={a,b})
  ll={v for v,_ in ret[key]}
  if not ll&{2,6,14}:
   yield a,b,'literal'
   if mark:yield a,b,'stem'
  if mark and not ll&{0,4,12}:
   yield a,b,'first';yield a,b,'second'

from itertools import combinations
def triple(es,ports,extra_mark=False,four=False):
    seen=set()
    for ss in combinations(range(len(ports)),3):
        for i in range(3):
            rem=tuple(ports[j] for j in range(len(ports)) if j not in ss)
            for mk in (range(-1,3) if extra_mark else (-1,)):
                ts=tuple(sorted((ports[j],'s1' if k==i else 's0',k==mk) for k,j in enumerate(ss)))
                key=(ts,rem)
                if key in seen:continue
                seen.add(key)
                ed=list(es)+[('s0','sc'),('s1','sc'),('s1','Z')]
                for a,b,z in ts:ed.extend([(a,'E'),('E','F'),('F',b)] if z else [(a,b)])
                adj=adjof(ed)
                if adj is not None and not witness(adj):
                    yield key,ed,rem+('Z','Z'),extra_mark and mk<0

def check_two_same(es,ports,labels):
    groups=[[i for i,x in enumerate(labels) if x==j] for j in '01']
    maj=next((g for g in groups if len(g)==4),[])
    if not maj:return
    for ab in combinations(maj,2):
        cd=[i for i in maj if i not in ab]
        ed=es+[(ports[i],'p0') for i in ab]+[(ports[i],'q0') for i in cd]
        aj=adjof(ed)
        assert aj is None or witness(aj),(ports,labels,ab,cd)

I=[('A','u'),('u','M'),('M','w'),('w','B')]
F=I+[('A','v'),('B','v'),('v','T')]
S=F+[('M','h'),('T','h'),('h','J')]
X=[('L','C'),('C','R'),('L','E'),('E','F'),('F','S'),('R','S'),('S','Z')]
X2=X+[('L','g'),('Z','g'),('g','k')]
ys=[(I,'AABBM','M'),(F,'ABMTT','AB'),(S,'ABJJT','T')]
xs=[(X,'LRZZ','R'),(X2,'RZkk','Z'),([('a','c'),('b','c')],'aabb','a')]
def pairs(ed1,ps1,s1,ed2,ps2,s2,k=3):
    e0=[('Y'+a,'Y'+b) for a,b in ed1]+[('X'+a,'X'+b) for a,b in ed2]
    cand=set()
    for ps in combinations(ps1,k):
        for qs in combinations(ps2,k):
            for qt in set(permutations(qs)):
                tt=tuple(sorted(zip(ps,qt)))
                if len(set((a in s1)^(b in s2) for a,b in tt))>1:continue
                if tt in cand: continue
                cand.add(tt)
                g=adjof(e0+[('Y'+a,'X'+b) for a,b in tt])
                if g and not witness(g):yield (tt,e0+[('Y'+a,'X'+b) for a,b in tt])

from itertools import permutations,product
def thick_result(a,b):
    ed1,ps1,s1=a;ed2,ps2,s2=b
    for tt,ed in pairs(*a,*b,3):
        p=list(ps1)
        q=list(ps2)
        for x,y in tt:
           p.remove(x);q.remove(y)
        assert len(p)==2 and len(q)==1
        p=['Y'+c for c in p]+['U','U']
        ed=ed+[('X'+q[0],'U')]
        # assign labels without relying on single-character names
        A=adjof(ed)
        def pm(S):
            if not S:return True
            x=min(S);return any(pm(S-{x,y}) for y in A[x]&S)
        rets={}
        for x,y in combinations(sorted(set(p)),2):
            def visit(v,S):
                if v==y:
                    yield len(S)-1,pm(set(A)-S)
                    return
                for z in A[v]-S:yield from visit(z,S|{z})
            rets[x,y]=sorted(set(visit(x,{x})))
        slot0=p[0]
        lab={slot0:0}
        for (x,y),rr in rets.items():
            if slot0 in (x,y):
                S={l%4//2 for l,b in rr if b}
                assert len(S)==1,(x,y,rr)
                lab[y if x==slot0 else x]=min(S)
        bad=[k for k,s in rets.items() if not any(l in (2,6,14) for l,b in s)]
        yield tt,ed,p,lab,rets,bad



P=[('A','u'),('u','B'),('B','v'),('v','C'),('C','w'),('w','D')]
K=[('O','a'),('a','A'),('O','b'),('b','B'),('O','c'),('c','C')]
def expand(ed,ps,i,history=()):
 g=adjof(ed)
 if not g or witness(g): return
 rt=data(g,ps);label=normalized_labels(rt,ps);m=list(options(ps,rt,False))
 yield ed,ps,{a for a,m in zip(ps,label) if m=='1'},history
 assert i<=3,(i,ps)
 for a,b,z in m:
  n,t='ghijklpqrsntxyzd'[i*2:i*2+2]
  p=list(ps);p.remove(a);p.remove(b)
  yield from expand(ed+[(a,n),(b,n),(n,t)],''.join(p)+t+t,i+1,history+((a,b),))
paths=list(expand(P,'AABCDD',0))
claws=list(expand(K,'AABBCC',0))



from functools import lru_cache
from itertools import product
names=('A','B','C','D')
def role(ps,sg,site):
 L=[a in sg for a in ps]
 return 'C' if len(set(L))==1 else 'S' if L.count(site in sg)==1 else 'D'
@lru_cache(None)
def seam_cached(a,b,k):
 return tuple(t for t,_ in pairs(*a,*b,k))
def seam(a,b,k):
 g=lambda z:(tuple(z[0]),z[1],frozenset(z[2]))
 return seam_cached(g(a),g(b),k)
R=([('a','q'),('q','b')],'aabb','a')
P=tuple((i,j) for i,j in product(range(2),range(2,4)))
CSS=((0,2,3),(1,3,2)),((0,2,2),(0,3,2),(1,2,2))
# Four-root cubic planar neighborhood replay
from itertools import combinations,permutations,product
import sys
from collections import Counter

def fan(ms,cs,tags,reps,ps,center):
    n=len(ps[center])
    rad0=[b if a==center else a for a,b,k in cs if center in (a,b)]
    sl={(a,b):x for (a,b,k),(x,y) in zip(cs,reps)}
    sl.update({(b,a):y for (a,b,k),(x,y) in zip(cs,reps)})
    leftovers=[list(p) for p in ps]
    for (a,b,k),(x,y) in zip(cs,reps):
        leftovers[a].remove(x);leftovers[b].remove(y)
    opp=set(range(2,4) if center<2 else range(2))
    same=next(iter(set(range(4))-opp-{center}))
    F=[(u,v) for u,v,k in cs]
    sw=lambda r,x,y:(x in ms[r][2])!=(y in ms[r][2])
    T=12-2*len(cs)
    U=sum(2*min(sum(x in M[2] for x in P),sum(x not in M[2] for x in P)) for M,P in zip(ms,ps))
    if U<T:return
    Q=(U-T)//2
    edges=[(names[i]+u,names[i]+v) for i,M in enumerate(ms) for u,v in M[0]]
    edges += [(names[a]+x,names[b]+y) for (a,b,k),H in zip(cs,tags) for x,y in H]
    for extras in [()]+[(r,) for r in opp-set(rad0)]+([tuple(sorted(opp))] if not rad0 else []):
     ins=rad0+list(extras)
     ords=[("n",j) for j in range(n-len(ins))]
     for p in permutations(range(1,n),max(len(ins)-1,0)) if ins else [()]:
      rad=[None]*n
      for i,r in zip((0,)+p,ins):rad[i]=r
      O=iter(ords);rad=[next(O) if r is None else r for r in rad]
      absent=sorted(set(range(4))-set(rad)-{center})
      for lens in product(range(2,6+4*Q,2),repeat=n):
        if sum(lens)>4*n+4*Q or sum((l-2)//4 for l in lens)>Q:continue
        locs=[(i,j) for i,l in enumerate(lens) for j in range(1,l)]
        cand=[[None]+[(i,j) for i,j in locs if (j%2)==int(r==same)] for r in absent]
        for L in product(*cand):
            at={l:r for l,r in zip(L,absent) if l is not None}
            if len(at)!=sum(l is not None for l in L):continue
            arcs=[[rad[i]]+[at.get((i,j),("a",i,j)) for j in range(1,l)]+[rad[(i+1)%n]] for i,l in enumerate(lens)]
            both={center}|set(ins)|set(at.values())
            rim={frozenset((a,b)) for arc in arcs for a,b in zip(arc,arc[1:])}
            if any(a!=center and b!=center and any(a in arc and b in arc for arc in arcs)
                   and frozenset((a,b)) not in rim for a,b in F):continue
            nbr={r:[] for r in both}
            spokes=list(zip([center]*n,rad))
            for a,b in [*spokes,*[(a,b) for arc in arcs for a,b in zip(arc,arc[1:])]]:
                if a in both and (a,b) not in sl:nbr[a].append(b)
                if b in both and (b,a) not in sl:nbr[b].append(a)
            if any(len(nbr[r])>len(leftovers[r]) for r in both):continue
            R=sorted(both)
            trip={r:[] for r in R}
            for j,arc in enumerate(arcs):
                trip[center].append((j,arc[0],arc[-1]))
                for i,r in enumerate(arc):
                    if r in both:
                        trip[r].append((j,center if i==0 else arc[i-1],center if i==len(arc)-1 else arc[i+1]))
            wanted=sum(((l//2)&1)<<j for j,l in enumerate(lens))
            groups=[]
            for r in R:
                dd={}
                fixed={v:t for (u,v),t in sl.items() if u==r}
                for p0 in set(permutations(leftovers[r],len(nbr[r]))):
                    slotr=fixed|dict(zip(nbr[r],p0))
                    mask=0
                    for j,u,v in trip[r]:
                        if sw(r,slotr[u],slotr[v]):mask ^= 1<<j
                    dd.setdefault(mask,[]).append(p0)
                groups.append(dd)
            for masks in product(*(tuple(g) for g in groups[:-1])):
                z=wanted
                for m in masks:z^=m
                if z not in groups[-1]:continue
                allm=masks+(z,)
                V=[l+2+2*sum((m>>j)&1 for m in allm) for j,l in enumerate(lens)]
                if min(V)<6 or sum(V)>6*n+4*Q:continue
                for opts in product(*(d[m] for d,m in zip(groups,allm))):
                    slot=sl|{(r,u):x for r,P in zip(R,opts) for u,x in zip(nbr[r],P)}
                    def phys(a,b):
                        return names[a]+slot[a,b] if isinstance(a,int) else str(a)
                    add=[(phys(a,b),phys(b,a)) for a,b in [*spokes,*[(a,b) for arc in arcs for a,b in zip(arc,arc[1:])]] if (a,b) not in sl]
                    g=adjof(edges+add)
                    if g and not witness(g):
                        yield lens,L,slot

checks=Counter(); ordinal=0
for i,A in enumerate(ys):
 if len(sys.argv)>1 and i!=int(sys.argv[1]):continue
 for j,C in enumerate(ys):
    if j<i:continue
    if j<i:continue
    ms=(A,R,C,R)
    for cs0 in combinations(P,2):
     if cs0!=((0,2),(1,3)):continue
     cs=tuple((*c,2) for c in cs0)
     if len({a for ab in cs0 for a in ab})==3 and Counter(a for ab in cs0 for a in ab).get(1,0)==2:continue
     if Counter(a for ab in cs0 for a in ab).get(3,0)==2:continue
     for tags in product(*(seam(ms[a],ms[b],k) for a,b,k in cs)):
       slots=[list(m[1]) for m in ms]
       et=[(names[f]+a,names[f]+b) for f,g in enumerate(ms) for a,b in g[0]]
       used=[[],[],[],[]]
       for (a,b,k),T in zip(cs,tags):
        for x,y in T:
         used[a].append(x);used[b].append(y)
         et.append((names[a]+x,names[b]+y))
       if any(Counter(p)-Counter(z) for p,z in zip(used,slots)):continue
       G=adjof(et)
       if not G or witness(G):continue
       for f,U in enumerate(used):
        for z in U:slots[f].remove(z)
       ordinal+=1
       if len(sys.argv)>3 and (ordinal-1)%int(sys.argv[2])!=int(sys.argv[3]):continue
       checks["signature"]+=1
       failed=[]
       def score(reps):
        pp=[p[:] for p in slots]
        singleton=0
        for (a,b,k),(x,y) in zip(cs,reps):
          pp[a].append(x);pp[b].append(y)
        for (a,b,k),(x,y) in zip(cs,reps):
          singleton+=(role(pp[a],ms[a][2],x)=='S')+(role(pp[b],ms[b][2],y)=='S')
        return sum(2*min(sum(x in M[2] for x in P),sum(x not in M[2] for x in P)) for M,P in zip(ms,pp)),-singleton
       for reps in sorted(product(*tags),key=score):
        ps=[p[:] for p in slots]
        for (a,b,k),(x,y) in zip(cs,reps):
           ps[a].append(x);ps[b].append(y)
        for center in sorted(range(4),key=lambda r:(len(ps[r]),-sum(r in ab[:2] for ab in cs))):
           v=next(fan(ms,cs,tags,reps,ps,center),None)
           if v is None:
              failed.append(center)
              break
        if failed:break
       if failed:checks["excluded"]+=1
       else:
           checks["unresolved"]+=1
           print("survivor",i,j,tags,v,flush=True)
assert checks.get("signature",0)==checks.get("excluded",0),checks
if len(sys.argv)==1:assert checks["excluded"]==118,checks
elif len(sys.argv)==2:assert checks["excluded"]==(72,42,4)[int(sys.argv[1])],checks
print(checks)
