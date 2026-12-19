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
from itertools import permutations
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

from itertools import permutations

P=[('A','u'),('u','B'),('B','v'),('v','C'),('C','w'),('w','D')]
K=[('O','a'),('a','A'),('O','b'),('b','B'),('O','c'),('c','C')]
def expand(ed,ps,i,history=()):
 g=adjof(ed)
 if not g or witness(g): return
 rt=data(g,ps);label=normalized_labels(rt,ps);m=list(options(ps,rt,False))
 for (a,b), opts in rt.items():
  assert {n%4 for n,good in opts if good}=={2*(label[ps.index(a)]!=label[ps.index(b)])}
 yield ed,ps,{a for a,m in zip(ps,label) if m=='1'},history
 assert i<=3,(i,ps)
 for a,b,z in m:
  n,t='ghijklpqrsntxyzd'[i*2:i*2+2]
  p=list(ps);p.remove(a);p.remove(b)
  yield from expand(ed+[(a,n),(b,n),(n,t)],''.join(p)+t+t,i+1,history+((a,b),))
paths=list(expand(P,'AABCDD',0))
claws=list(expand(K,'AABBCC',0))
assert (len(paths),len(claws))==(7,4)
fan_total=0

from functools import lru_cache
from itertools import product
dy={4,8,16}
@lru_cache(None)
def lengths(ed,a,b):
 if a=='-' and b=='-':return (0,)
 adj=adjof(ed)
 def visit(v,seen):
  if v==b:return {len(seen)-1}
  return set().union(*(visit(n,seen|{n}) for n in adj[v]-seen))
 return tuple(sorted(visit(a,{a})))
def path(a,b,k,p='-',q='-'):
 if a>b:return ((b,a),k,q,p)
 return ((a,b),k,p,q)
@lru_cache(None)
def closes(ed,pa):
 ns={};n=0
 for (a,b),k,p,q in pa:
  ns.setdefault(a,[]).append((b,p))
  ns.setdefault(b,[]).append((a,q))
  n+=k
 if any(len(x)!=2 for x in ns.values()):return False
 todo=[next(iter(ns))];seen=set(todo)
 for u in todo:
  for v,_ in ns[u]:
   if v not in seen:seen.add(v);todo.append(v)
 if len(seen)!=len(ns):return False
 wants=[lengths(ed,x[0][1],x[1][1]) for x in ns.values()]
 return any(n+sum(t) in dy for t in product(*wants))
@lru_cache(None)
def traces(ports,sign):
 Lport=[('-', '-')]*4
 Lport[0]=ports if len(ports)==2 else ports*2
 out=set()
 switch=int(len(ports)==2 and ((ports[0] in sign)!=(ports[1] in sign)))
 for inter in range(2 if len(ports)==2 else 1):
    cap=14+4*inter+2*switch if len(ports)==2 else 18
    for L in product(range(4,cap-10,2),repeat=4):
      if sum(L)>cap or (sum(L)-cap)%4:continue
      side=[path(i,(i+1)%4,L[i]-1,Lport[i][1],Lport[(i+1)%4][0]) for i in range(4)]
      gp=[(0,1) if (i!=0 or len(ports)==1) and inter and L[i-1]>=6 and L[i]>=6 else (0,) for i in range(4)]
      for r in product(*gp):
       diag=[path((i-1)%4,(i+1)%4,L[i-1]+L[i]-4-4*r[i],Lport[i-1][1],Lport[(i+1)%4][0]) for i in range(4) if i!=0 or len(ports)==1]
       if len(ports)==1:
        out.add(tuple(sorted(set(side+diag))))
        continue
       for C in range(6,7+cap-sum(L),4):
        for f in range(1+int(inter and (L[3]>4 or L[0]>4))):
         q=L[3]+L[0]+C-6-2*switch-4*f
         if q>0:out.add(tuple(sorted(set(side+diag+[path(3,1,q)]))))
 return tuple(sorted(out))
@lru_cache(None)
def pairgood(ed,a,b):
 return not any(closes(ed,tuple(sorted((x,y)))) for x,y in product(a,b))
def survive(ed,a,b,c):
 for A,B in product(a,b):
  if not pairgood(ed,A,B):continue
  for C in c:
   if not pairgood(ed,A,C) or not pairgood(ed,B,C):continue
   if not any(closes(ed,tuple(sorted(q))) for q in product(A,B,C)):
    return A,B,C
 return None
for i,(core,slots,sign,_) in enumerate(paths+claws):
 for d,cuts in enumerate(((2,2,2),(2,2,1),(2,1,1),(1,1,1))):
  stats=Counter()
  seen=set()
  for selection in set(permutations(slots,6-d)):
   a=selection[:cuts[0]]; b=selection[cuts[0]:sum(cuts[:2])];c=selection[sum(cuts[:2]):]
   key=tuple(sorted((a,b,c)))
   if key in seen:continue
   seen.add(key)
   g=survive(tuple(core),traces(a,frozenset(sign)),traces(b,frozenset(sign)),traces(c,frozenset(sign)))
   stats['cases']+=1
   assert not g,(i,d,a,b,c,g)
  print(i,d,stats)
