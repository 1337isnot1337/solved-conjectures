from itertools import combinations_with_replacement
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


# Three cubic real shorts and one artificial cap in Heawood.
lines=tuple(frozenset(((j+0)%7,(j+1)%7,(j+3)%7)) for j in range(7))
H=tuple(sorted((i,7+j) for j,S in enumerate(lines) for i in S))
neigh={v:tuple(w if u==v else u for u,w in H if v in (u,w)) for v in range(14)}
autom=[]
for p in permutations(range(7)):
    L=tuple(frozenset(p[x] for x in S) for S in lines)
    if set(L)==set(lines):autom.append(p+tuple(7+lines.index(S) for S in L))
assert len(autom)==168
cutsets={frozenset()}
for k in range(1,8):
 for W in combinations(range(14),k):
    S=set(W);C0=frozenset((a,b) for a,b in H if (a in S)!=(b in S))
    if len(C0)<=4:cutsets.add(C0)
total=Counter()
for A,B in permutations(range(7),2):
 for C,K in product(neigh[A],neigh[B]):
    if C==K:continue
    Z=(A,B,C,K)
    if Z!=min(tuple(p[x] for x in Z) for p in autom):continue
    total['placements']+=1
    e0=[(str(v)+a,str(v)+b) for v in (A,B,C) for a,b in (('a','m'),('m','b'))]
    e0+=[(str(A)+'b',str(C)+'b')]
    pp={A:[n for n in neigh[A] if n!=C],C:[n for n in neigh[C] if n!=A]}
    for x,y,z in product(pp[A],pp[C],neigh[B]):
     special={A:x,C:y,B:z}
     E=e0[:]
     def u(v,w):return str(v)+('b' if special[v]==w else 'a') if v in special else 'v'+str(v)
     for a,b in H:
      if K not in (a,b):E.append((u(a,b),u(b,a)))
     g=adjof(E);assert g
     total['states']+=1
     if witness(g):total['physical']+=1;continue
     allowed=any(frozenset((a,b) for a,b in H if (a==K and b==t or special.get(a)==b)!=(b==K and a==t or special.get(b)==a)) in cutsets for t in (None,*neigh[K]))
     total['survives signing' if allowed else 'sign excluded']+=1
     if allowed:print('residual',Z,special,flush=True)
assert total=={'states':36,'physical':36,'placements':3},total
print(total)# Returns on the two sides avoiding the cap, plus their diagonal.
D=set()
for i,j in product((0,1),repeat=2):
 cap=14+4*i+2*j
 for a,b,u,v in product(range(4,cap-10,2),repeat=4):
    if a+b+u+v>cap or (a+b+u+v-cap)%4:continue
    for t in ((0,1) if i and u>=6 and v>=6 else (0,)):
        D.add((u-1,v-1,u+v-4-4*t))
def pair(x,y):return any(a+b in (4,8,16) for a,b in zip(x,y))
survive=set()
for x,y,z in combinations_with_replacement(sorted(D),3):
 if pair(x,y) or pair(y,z) or pair(z,x):continue
 if any(x[a]+y[b]+z[c] in (4,8,16) for a,b,c in permutations(range(3))):continue
 survive.add((x,y,z))
assert survive=={((3,5,6),)*3,((5,3,6),)*3},survive
print("cap-free residual return triples",sorted(survive))
