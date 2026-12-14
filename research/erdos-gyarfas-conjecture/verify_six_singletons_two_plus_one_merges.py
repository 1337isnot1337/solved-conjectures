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

large=paths+claws
short=([('a','c'),('c','b')],'aabb',{'a'})
small=ys
from functools import lru_cache
@lru_cache(None)
def seampatterns_cached(a,b,k):
    return seampatterns(a,b,k)
def seam(a,b,k):
    return seampatterns_cached((tuple(a[0]),a[1],frozenset(a[2])),(tuple(b[0]),b[1],frozenset(b[2])),k)
def seampatterns(a,b,k):
    if k==0:return [()]
    return [t for t,_ in pairs(*a,*b,k)]
def remaining(p,t,u):
    z=list(p)
    for a,_ in t+u:z.remove(a)
    return ''.join(z)
def joint(a,b,c,k,m):
    e0=[('L'+x,'L'+y) for x,y in a[0]]+[('Y'+x,'Y'+y) for x,y in b[0]]+[('R'+x,'R'+y) for x,y in c[0]]
    for t,u in product(seam(a,b,k),seam(a,c,m)):
        if (Counter(x for x,y in t+u)-Counter(a[1])):continue
        e=e0+[('L'+x,'Y'+y) for x,y in t]+[('L'+x,'R'+y) for x,y in u]
        z=adjof(e)
        if z and not witness(z): yield t,u,e




# Extend a nonadjacent virtual decagon by its genuine exterior arc.
for core,p,sg,h in paths:
 for order in set(permutations(p)):
  if any((order[i] in sg)==(order[(i+1)%6] in sg) for i in range(6)):continue
  E=core+[(a,'N'+str(i)) for i,a in enumerate(order)]
  E += [(u,v) for i in range(5) for u,v in zip(('N'+str(i),'C'+str(i)),('C'+str(i),'N'+str(i+1)))]
  for length in (6,10):
    arc=['N5']+['q'+str(i) for i in range(length-1)]+['N0']
    assert witness(adjof(E+list(zip(arc,arc[1:])))),(p,order,length)

Q=[('a','s'),('b','s')]
W=[(I+Q+[('A','f'),('B','f'),('f','a')],'AMBabb'),(F+Q+[('M','f'),('T','f'),('f','a')],'ABTabb')]

merged=[z for ed,p in W for z in expand(ed,p,0)]
assert len(merged)==10
for a in merged:
 for b in (paths+claws+merged):
  for k in (5,6):
   s=seam(a[:3],b[:3],k)
   assert not s,('six seam',a[1],b[1],k,s)
for a in merged:
 assert all(not seam(a[:3],b,4) for b in small)
 assert not seam(a[:3],short,4)
 print('three-tag seams to genuine short',a[1],len(seam(a[:3],short,3)))
large=merged
paths=merged
claws=merged

for Y,yp,ysign in [([('A','u'),('u','M'),('M','w'),('w','B'),('A','v'),('B','v'),('v','T')],'ABMTT','AB')]:
 if len(ysign)!=2: continue
 t=Counter()
 for xc,xp,xsg,_ in paths:
  for order in sorted(set(permutations(xp))):
   if any((order[i] in xsg)==(order[(i+1)%6] in xsg) for i in range(6)):continue
   for sel in set(permutations(yp,3)):
    z0,z1,z2=sel
    if (z0 in ysign)!=(z1 in ysign) or (z0 in ysign)==(z2 in ysign):continue
    E=[('X'+a,'X'+b) for a,b in xc]+[('Y'+a,'Y'+b) for a,b in Y]
    E += [('X'+x,'N'+str(i)) for i,x in enumerate(order) if i!=0]
    E += [('X'+order[0],'Y'+z0)]
    E += [(u,v) for i in range(5) for u,v in zip((('Y'+z1 if i==0 else 'N'+str(i)),'C'+str(i)),('C'+str(i),'N'+str(i+1)))]
    arc=['N5','q1','q2','q3','Y'+z2]
    E+=list(zip(arc,arc[1:]))
    g=adjof(E);w=witness(g) if g else None;t[len(w) if w else None]+=1
    assert w,(xp,order,sel)

 print('adjacent long-sector fans',yp,t)

cnt=Counter()
for core,ps,sg,h in claws:
 for order in set(permutations(ps)):
  if sum((order[i] in sg)!=(order[(i+1)%6] in sg) for i in range(6))!=4:continue
  if any((order[j] in sg)!=(order[0] in sg) for j in (1,5)):continue
  E=list(core)+[(x,'N'+str(i)) for i,x in enumerate(order) if i]
  E += [(order[0],'r0'),('r0','r1'),('r1','N0')]
  E += [(u,v) for i in range(6) for u,v in zip(('N'+str(i),'C'+str(i)),('C'+str(i),'N'+str((i+1)%6)))]
  w=witness(adjof(E));cnt[(ps,len(w) if w else None)]+=1
  assert w,(ps,order)

print('claw and short-star fans',cnt)

t=Counter()
for X,p,s,h in paths+claws:
 for i,j in combinations(range(6),2):
  if (p[i] in s)==(p[j] in s):continue
  keep=''.join(x for k,x in enumerate(p) if k!=j)
  for o in set(permutations(keep)):
   if o[0]!=p[i]:continue
   zeros=[k for k in range(5) if (o[k] in s)==(o[(k+1)%5] in s)]
   if len(zeros)!=1 or zeros[0] not in (0,4):continue
   sil=zeros[0]
   E=X+[(a,'N'+str(k)) for k,a in enumerate(o) if k]
   E += [(o[0],'r0'),('r0','r1'),('r1','r2')]
   for k in range(5):
    a=('r2' if sil==0 else 'r0') if k==0 else 'N'+str(k)
    b=('r2' if sil==4 else 'r0') if k==4 else 'N'+str(k+1)
    E += [(a,'C'+str(k)),('C'+str(k),b)]
   g=adjof(E);w=witness(g) if g else None
   t[p,len(w) if w else None]+=1
   assert w,(p,o,p[i],p[j])

print('one-double fans at cubic short root',t)

n=Counter()
def role(ps,sign,site):
 L=[a in sign for a in ps]
 return 'C' if len(set(L))==1 else 'S' if L.count(site in sign)==1 else 'D'
for i,a in enumerate(large):
 for j,b in enumerate(small):
  for t,u,e in joint(a[:3],b,short,3,2):
   n['all']+=1
   good=[]
   for x,y in t:
    for p,q in u:
     ls=remaining(a[1],t,u)+x+p
     ys=remaining(b[1],tuple((v,w) for w,v in t),())+y
     rs=remaining(short[1],tuple((v,w) for w,v in u),())+q
     states=role(ls,a[2],x)+role(ls,a[2],p)+role(ys,b[2],y)+role(rs,short[2],q)
     good.append(states)
   if all(g=='DDDD' for g in good):
    print(i,j,t,u,good);n['always']+=1

print('cubic simultaneous seam signatures',n)

assert n=={'all':12},n
for core,p,sg,h in merged:
    for order in set(permutations(p)):
      if any((order[i] in sg)==(order[(i+1)%6] in sg) for i in range(6)):continue
      E=core+[(a,'N'+str(i)) for i,a in enumerate(order)]
      E += [(u,v) for i in range(5) for u,v in zip(('N'+str(i),'C'+str(i)),('C'+str(i),'N'+str(i+1)))]
      for length in (2,6,10):
       arc=['N5']+['q'+str(i) for i in range(length-1)]+['N0']
       assert witness(adjof(E+list(zip(arc,arc[1:])))),(p,order,length)
thick_count=0
for X in merged:
 for T in seam(X[:3],short,3):
    thick_count+=1
    p=list(X[1]);q=list(short[1])
    for x,y in T:p.remove(x);q.remove(y)
    tr={'a':'L','b':'R','c':'z0'}
    E=X[0]+[(tr[a],tr[b]) for a,b in short[0]]+[('W',tr[q[0]])]+[(a,tr[b]) for a,b in T]
    states=list(expand(E,''.join(p)+'WW',0))
    assert len(states)==1,(X[1],T,states)
    for g,ps,sg,h in states:
      assert all(not seam((g,ps,sg),Y,5) for Y in small)
assert thick_count==8,thick_count

# The unmerged thick class on opposite types is the initial five-port
# overlap and one genuine short star, up to its leaf exchange.
x3=[]
for i,Y in enumerate(small):
   assert not seam(Y,short,4)
   ts=seam(Y,short,3)
   assert len(ts)==(2 if i==0 else 0),(i,ts)
assert not seam(short,short,3)
assert all(not seam(Y,Z,4) for Y,Z in product(small,repeat=2))
K0=I+short[0]+[('A','a'),('B','a'),('M','b')]
const=(K0+[('b','W')],'ABWW','')
assert all(not seam(const,Y,3) for Y in small)
assert not seam(const,const,2)
mer=K0+[('b','e'),('e','z'),('z','f')]
mstates=list(expand(mer,'ABeff',0))
assert len(mstates)==1
assert all(not seam(z[:3],Y,5) for z in mstates for Y in small)
fan_count=0
for i,Y in enumerate(small):
 for tt,E in pairs(*const,*Y,2):
  if i!=1:
   assert i==0 and {q for p,q in tt}=={'A','B'}
   continue
  assert {q for p,q in tt}=={'M','T'}
  for x,y in tt:
   alt=next(t for t in tt if t!=(x,y))
   other=list(const[1]);other.remove(x);other.remove(alt[0])
   for u,v in set(permutations(other)):
    for a,b in [('A','B'),('B','A')]:
     F=E+[('Y'+u,'N0'),('Y'+v,'N1')]
     arcs=[('X'+a,'s0','N0'),('N0','s1','s2','s3','N1'),('N1','s4','X'+b)]
     F += [(p,q) for arc in arcs for p,q in zip(arc,arc[1:])]
     assert witness(adjof(F)),(tt,x,y,u,v,a,b)
     fan_count+=1
assert fan_count==40,fan_count
print('checked eight merged thick states and forty constant-root rim assignments')
