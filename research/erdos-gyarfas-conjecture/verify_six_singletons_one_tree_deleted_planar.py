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

from itertools import product

from functools import lru_cache
from itertools import combinations_with_replacement
@lru_cache(None)
def excesses(n,cap):
 return [tuple(a.count(j) for j in range(n)) for z in range(cap+1) for a in combinations_with_replacement(range(n),z)]
@lru_cache(None)
def masks(n,i,e,u):
 return [p for p in product(range(4),repeat=n) if p.count(3)<=i and p.count(1)+p.count(2)<=u-i and i-p.count(3)<=e*(e-1)//2]
def seam_sets(xp,xs,d):
 forms=set()
 for P in combinations(range(6),2*d):
  def partitions(z):
   if not z:yield ();return
   for i in range(1,len(z)):
    for rest in partitions(z[1:i]+z[i+1:]):
     yield ((z[0],z[i]),)+rest
  for part in partitions(P):
   tags=tuple(tuple(sorted((xp[i],xp[j]))) for i,j in part)
   # all same-site literal copies at a short leaf would repeat; opposite short leaves require opposite X labels
   if any(a==b for a,b in tags):continue
   rest=''.join(sorted(xp[k] for k in range(6) if k not in P))
   forms.add((tuple(sorted(tags)),rest))
 return forms
def noouter(xc,pairs,rest,xs):
 G=xc[:]
 for j,(a,b) in enumerate(pairs):
    l='aa'+str(j);r='bb'+str(j);c='cc'+str(j)
    G.extend([(l,c),(c,r),(a,l),(b,l if (a in xs)==(b in xs) else r)])
 g=adjof(G)
 return not g or witness(g)
def prepare(pairs,rest,xs):
 for pick in product((0,1),repeat=len(pairs)):
  mask=sorted((pair[z],3 if (pair[0] in xs)==(pair[1] in xs) else 4,pair[1-z]) for pair,z in zip(pairs,pick))
  yield tuple(sorted(mask+[(x,0,'-') for x in rest]))
def orient_fan(xc,xs,ext,d):
 n=len(ext);u=3-d
 for o in sorted(set(permutations(ext))):
    if o!=min(o[j:]+o[:j] for j in range(n)):continue
    slots=[x[0] for x in o];types=[x[1] for x in o]
    sw=[int((slots[k] in xs)!=(slots[(k+1)%n] in xs)) for k in range(n)]
    g=sum(sw)
    for i in range(u+1):
        q=(g+6+2*i-(12-2*d))//2
        if q<0:continue
        free=[k for k,t in enumerate(types) if t==0]
        pair=[k for k,t in enumerate(types) if t==4]
        for mp in masks(len(free),i,q,u):
            for m0 in product((1,2),repeat=len(pair)):
                mp1=types[:]
                for f,m in zip(free,mp):mp1[f]=m
                for f,m in zip(pair,m0):mp1[f]=m
                needs=[sw[j]+(mp1[j]&1)+((mp1[(j+1)%n]>>1)&1) for j in range(n)]
                if sum(t>=2 for t in needs)>q:continue
                cap=q-int(mp.count(3)<i)
                A=xc[:];L=[];R=[]
                for j,m in enumerate(mp1):
                    w='N'+str(j);A.append((slots[j],w))
                    if m:
                        c='Lc'+str(j);v='L'+str(j)
                        A.extend(((w,c),(c,v)))
                    if types[j]: A.append((o[j][2],w if types[j]==3 else v))
                    else:v=w
                    L.append(v if (m&2) else w);R.append(v if (m&1) else w)
                for e in excesses(n,cap):
                    if any(m>1+2*f for m,f in zip(needs,e)):continue
                    E=A[:]
                    for j in range(n):
                        length=4+4*e[j]-2*needs[j]
                        arc=[R[j]]+[f'q{j}-{k}' for k in range(length-1)]+[L[(j+1)%n]]
                        E+=list(zip(arc,arc[1:]))
                    if not witness(adjof(E)):
                      return (o,tuple(mp1),tuple(e),i)
 return None
counts=Counter()
for xc,xp,xs,h in paths+claws:
 for d in (1,2,3):
    sta=Counter();cache={}
    for ps,rest in sorted(seam_sets(xp,xs,d)):
        if noouter(xc,ps,rest,xs):sta['direct']+=1;continue
        states=set(prepare(ps,rest,xs))
        for e in sorted(states):
            if e not in cache:cache[e]=orient_fan(xc,xs,e,d)
        if all(cache[e] is not None for e in states):
            print('surv',xp,h,d,ps,rest,[(e,cache[e]) for e in sorted(states)][:3])
            raise AssertionError((xp,h,d,ps,rest))
        else:sta['excluded']+=1
    counts.update(sta)
    print(xp,h,d,sta)
print('all deleted-seam signatures',counts)

short=([('a','c'),('c','b')],'aabb',{'a'})
ct=0
for i,X in enumerate(paths+claws):
 assert not list(pairs(*X[:3],*short,4))
 for t,_ in pairs(*X[:3],*short,3):
  ct+=1;assert i==0
  p=list(X[1]);q=list(short[1])
  for x,y in t:p.remove(x);q.remove(y)
  states=list(expand(X[0]+short[0]+[('W',q[0])]+list(t),''.join(p)+'WW',0))
  assert len(states)==1,states
  for c,ports,sg,h in states:
   assert sorted([len(ports)-sum(x in sg for x in ports),sum(x in sg for x in ports)])==[2,3]
   assert not list(pairs(c,ports,sg,*short,3))
assert ct==8,ct
print('thick initial path signatures',ct)
