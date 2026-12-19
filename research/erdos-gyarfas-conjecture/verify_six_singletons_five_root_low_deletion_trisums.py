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


from functools import lru_cache
from collections import Counter
dy={4,8,16}
def edge(a,b,k,u,v):
 return (a,b,k,u,v) if a<b else (b,a,k,v,u)
@lru_cache(None)
def records(s,ports,h):
 # s is the only corner taking two separate physical slots.
 Lp=[('-', '-')]*4
 if s>=0: Lp[s]=ports
 if s<0:
  shape=([6 if j==i else 4 for j in range(4)] for i in range(4))
  for L in shape:
   side=[edge(i,(i+1)%4,L[i]-1,Lp[i][1],Lp[(i+1)%4][0]) for i in range(4)]
   diag=[edge((i-1)%4,(i+1)%4,L[i-1]+L[i]-4,Lp[i-1][1],Lp[(i+1)%4][0]) for i in range(4)]
   # Fixed corners are injected by the caller.
   yield0=tuple(sorted(set(side+diag)))
   # records() returns immutable tuple downstream
   if "out" not in locals():out=set()
   out.add(yield0)
  return tuple(sorted(out))
 out=set()
 for inter in (0,1):
  cap=14+4*inter+2*h
  for L in product(range(4,cap-10,2),repeat=4):
   if sum(L)>cap or (sum(L)-cap)%4:continue
   side=[edge(i,(i+1)%4,L[i]-1,Lp[i][1],Lp[(i+1)%4][0]) for i in range(4)]
   can=[(0,1) if i!=s and inter and L[i-1]>=6 and L[i]>=6 else (0,) for i in range(4)]
   for r in product(*can):
    diag=[edge((i-1)%4,(i+1)%4,L[i-1]+L[i]-4-4*r[i],Lp[i-1][1],Lp[(i+1)%4][0]) for i in range(4) if i!=s]
    for C in range(6,7+cap-sum(L),4):
     for f in range(1+int(inter and (L[s-1]>4 or L[s]>4))):
      t=L[s-1]+L[s]+C-6-2*h-4*f
      if t>0:
       i,jj=(s-1)%4,(s+1)%4
       out.add(tuple(sorted(set(side+diag+[edge(i,jj,t,Lp[i][1],Lp[jj][0])]))))
 return tuple(sorted(out))

def inject(z,fixed):
 return tuple(sorted((a,b,k,fixed.get(a,u),fixed.get(b,v)) for a,b,k,u,v in z))
@lru_cache(None)
def allret(core,a,b):
 if a==b:return (0,)
 A=adjof(core)
 def visit(v,S):
  if v==b:yield len(S)-1;return
  for w in A[v]-S:yield from visit(w,S|{w})
 return tuple(sorted(set(visit(a,{a}))))
def close(es,core,S):
 W={}
 n=0
 for a,b,k,u,v in es:
  W.setdefault(a,[]).append(u);W.setdefault(b,[]).append(v);n+=k
 if len(W)!=len(es) or any(len(L)!=2 for L in W.values()):return False
 op=[]
 for w,(a,b) in W.items():
  if w==0:op.append(allret(core,a,b))
  elif w==S:op.append((0,) if a==b else (2,))
  else:op.append((0,))
 return any(n+sum(x) in dy for x in product(*op))
@lru_cache(None)
def pairs_ok(A,B,core,S):
 return any(close((a,b),core,S) for a in A for b in B)
def triple_ok(A,B,C,core,S):
 return any(close((a,b,c),core,S) for a,b,c in product(A,B,C))

def cubic_two():
 out=set()
 for L in product(range(4,11,2),repeat=4):
  if sum(L) not in (18,22):continue
  side=[edge(i,(i+1)%4,L[i]-1,'-','-') for i in range(4)]
  for corr in product(*[(0,1) if L[i-1]>=6 and L[i]>=6 else (0,) for i in range(4)]):
   diag=[edge((i-1)%4,(i+1)%4,L[i-1]+L[i]-4-4*corr[i],'-','-') for i in range(4)]
   out.add(tuple(sorted(set(side+diag))))
 return tuple(sorted(out))


@lru_cache(None)
def interior_two():
 out=set()
 for inter in range(3):
  cap=18+4*inter
  for L in product(range(4,cap-10,2),repeat=4):
   if sum(L)>cap or (sum(L)-cap)%4:continue
   side=[edge(i,(i+1)%4,L[i]-1,'-','-') for i in range(4)]
   for corr in product(*[(0,1) if inter and L[i-1]>=6 and L[i]>=6 else (0,) for i in range(4)]):
    diag=[edge((i-1)%4,(i+1)%4,L[i-1]+L[i]-4-4*corr[i],'-','-') for i in range(4)]
    out.add(tuple(sorted(set(side+diag))))
 return tuple(sorted(out))

def table(spec,X,S,R,sg):
 if spec=="one":return tuple(inject(t,{0:X[0],S:R[0]}) for t in records(-1,(),0))
 if spec=="c2":return tuple(inject(t,{0:X[0],S:R[0]}) for t in cubic_two())
 if spec=="n2":return tuple(inject(t,{0:X[0],S:R[0]}) for t in interior_two())
 if spec=="A":
  h=int((X[0] in sg)!=(X[1] in sg))
  return tuple(inject(t,{S:R[0]}) for t in records(0,X,h))
 if spec=="S":
  assert S>0
  return tuple(inject(t,{0:X[0]}) for t in records(S,R,int(R[0]!=R[1])))
 raise ValueError(spec)

def run(core,ps,sg,phase):
 total=Counter();samples=[]
 core=tuple(core)
 if phase=="zero":cfg=[("A","A","n2",None)]+[("A","A","S",s) for s in (1,2)]
 elif phase=="one-A":cfg=[("A","one","n2",None)]+[("A","one","S",s) for s in (1,2)]
 elif phase=="one-B":cfg=[("A","A","c2",None)]+[("A","A","one",s) for s in (1,2)]
 else:raise ValueError(phase)
 for A,B,C,S in cfg:
  a=2;b=2 if B=="A" else 1
  t=Counter()
  done=set()
  for X in sorted(set(permutations(ps,a+b+1))):
   p=(X[:a],X[a:a+b],X[-1:])
   slotorders={tuple("----")} if S is None else (set(permutations("aabb")) if C=="S" else set(permutations("aab")))
   for L in sorted(slotorders):
    if S is None:R=("-",)
    else:R=L
    q=(R[:1],R[1:2],R[2:])
    if S is None:q=(("-",),)*3
    if A==B:
     key=tuple(sorted(((p[0],q[0]),(p[1],q[1]))))+(p[2],q[2])
     if key in done:continue
     done.add(key)
    U,V,W=[table(g,p[i],-1 if S is None else S,q[i],sg) for i,g in enumerate((A,B,C))]
    t["slots"]+=1
    s=-1 if S is None else S
    for u,v in product(U,V):
     if pairs_ok(u,v,core,s):continue
     for w in W:
      t["triples"]+=1
      if pairs_ok(u,w,core,s) or pairs_ok(v,w,core,s) or triple_ok(u,v,w,core,s):continue
      t["residual"]+=1
      if len(samples)<4:samples.append((p,R,A,B,C,S,u,v,w))
  print(phase,ps,A,B,C,S,t,flush=True)
  total.update(t)
 return total,samples

expected={"zero":{'triples':19264,'slots':980},"one-A":{'triples':16320,'slots':1950},"one-B":{'triples':2544,'slots':528}}
for phase,want in expected.items():
    got=Counter()
    for Y in ys:
        res,samples=run(*Y,phase)
        assert not samples and not res['residual'],(phase,Y[1],res,samples)
        got.update(res)
    assert got==want,(phase,got,want)
    print(phase,got,flush=True)
