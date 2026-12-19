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


import sys
def shut(es,spec):
 W={}
 n=0
 for a,b,k,u,v in es:
  W.setdefault(a,[]).append(u);W.setdefault(b,[]).append(v);n+=k
 if len(W)!=len(es) or any(len(L)!=2 for L in W.values()):return False
 for v,(a,b) in W.items():
  if v in spec and a!=b:n+=2
 return n in dy
@lru_cache(None)
def pair_ok(U,V,spec):
 return any(shut((a,b),spec) for a in U for b in V)

@lru_cache(None)
def tab(cubic,own,L,attach):
 F=(records(-1,(),0) if own>=0 else cubic_two()) if cubic else (records(own,L,int(L[0]!=L[1])) if own>=0 else interior_two())
 return tuple(inject(x,dict(attach)) for x in F)
def words(cubic):
 if cubic:return tuple(w for w in sorted(set(permutations("aab"))) if w[0]=='a')
 return tuple(w for w in sorted(set(permutations("aabb"))) if w[0]=='a')

def audit(d):
    count=Counter();samples=[];by_flag=Counter();sums=Counter()
    for exists in product((0,1),repeat=3):
     if any(exists[i]>exists[i+1] for i in range(2) if (i<d)==(i+1<d)):continue
     ids=[i for i,v in enumerate(exists) if v]
     nn=len(ids)
     for corners in permutations(range(4),nn):
      if nn and corners[0]!=0:continue
      if nn>=2 and corners[1]==3:continue
      if nn==3 and corners[1]==2 and corners[2]==3:continue
      pos=dict(zip(ids,corners));spec=frozenset(corners)
      for labels in product(*(words(j<d) for j in ids)):
       V=dict(zip(ids,labels));T=[]
       for i in range(3):
        fixed=[]
        for j in ids:
         if i==j and j>=d:continue
         if i==j:z=V[j][0]
         else:z=V[j][(1 if j<d else 2)+[k for k in range(3) if k!=j].index(i)]
         fixed.append((pos[j],z))
        T.append(tab(i<d,pos.get(i,-1),V[i][:2] if i in V and i>=d else (),tuple(sorted(fixed))))
       count['boundary']+=1
       for A,B in product(*T[:2]):
        if pair_ok(A,B,spec):continue
        for C in T[2]:
         count['triples']+=1
         if pair_ok(A,C,spec) or pair_ok(B,C,spec):continue
         if any(shut((a,b,c),spec) for a,b,c in product(A,B,C)):continue
         count['residual']+=1;by_flag[exists]+=1
         sums[tuple(sorted(sum(r[2]+1 for r in z if (r[1]-r[0])%2==1) for z in (A,B,C)))]+=1
         if len(samples)<3:samples.append((exists,pos,V,A,B,C))
     print(d,exists,count,flush=True)
    print(d,count,by_flag,sums,flush=True)
    return count,by_flag
expected=((505832,103,20),(79264,90,0),(13704,62,0),(1904,35,0))
for d,w in enumerate(expected):
    got,flag=audit(d)
    assert (got['triples'],got['boundary'],got['residual'])==w,(d,got,w)
    assert not any(v for k,v in flag.items() if any(k)),flag
