import sys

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

from subprocess import check_output
def fan(ms,cs,tags,reps,ps,center,SW,orders,additional=None):
    n=len(ps[center])
    D=[{x:i for i,x in enumerate(sorted({x for edge in g[0] for x in edge}))} for g in ms]
    left=[list(p) for p in ps]
    for (u,v,k),(x,y) in zip(cs,reps):
        left[u].remove(x);left[v].remove(y)
    T=12-2*len(cs);U=sum(SW)
    data=[center,n,(U-T)//2,int(additional is not None)]
    for j,M in enumerate(ms):data += [sum(1<<D[j][x] for x in M[2]),len(ps[j]),sum(x in M[2] for x in ps[j]),SW[j],len(left[j]),*[D[j][x] for x in orders[j]],*[D[j][x] for x in left[j]]]
    if additional is None:additional=[]
    for a,b,x,y in additional:
        if x is not None:left[a].remove(x);left[b].remove(y)
    data[4:]=[]
    for j,M in enumerate(ms):data += [sum(1<<D[j][x] for x in M[2]),len(ps[j]),sum(x in M[2] for x in ps[j]),SW[j],len(left[j]),*[D[j][x] for x in orders[j]],*[D[j][x] for x in left[j]]]
    data+=[len(cs)+len(additional)]
    for (u,v,k),(x,y) in zip(cs,reps):data += [u,v,D[u][x],D[v][y]]
    for a,b,x,y in additional:data += [a,b,D[a][x] if x is not None else -1,D[b][y] if y is not None else -1]
    ed=[(16*j+D[j][a],16*j+D[j][b]) for j,g in enumerate(ms) for a,b in g[0]]
    ed += [(16*u+D[u][x],16*v+D[v][y]) for (u,v,k),H in zip(cs,tags) for x,y in H]
    ed += [(16*a+D[a][x],16*b+D[b][y]) for a,b,x,y in additional if x is not None]
    data+=[len(ed)]
    for a,b in ed:data += [a,b]
    val=check_output(['./fan'],input=" ".join(map(str,data)),text=True).strip()
    assert val in ('0','1')
    if val=='1':yield True

modes=(
 ((0,2,2),(0,3,2),(1,4,2)),
 ((0,2,2),(0,3,2)),
 ((0,2,2),(1,3,2)),
 ((0,2,2),),
 ((1,2,2),),
 ())
names=('A','B','C','D','E')
i0=int(sys.argv[2]);mode=int(sys.argv[1])
F=modes[mode]
F0={(a,b) for a,b,k in F}
tally=Counter()
for i,Y in enumerate(ys):
 if i!=i0:continue
 ms=(Y,R,R,R,R)
 for T in product(*(seam(ms[a],ms[b],k) for a,b,k in F)):
  pp=[list(g[1]) for g in ms]
  used=[[] for _ in ms]
  physical=[(names[j]+a,names[j]+b) for j,g in enumerate(ms) for a,b in g[0]]
  for (a,b,k),S in zip(F,T):
   for x,y in S:
    used[a].append(x);used[b].append(y)
    physical.append((names[a]+x,names[b]+y))
  if any(Counter(q)-Counter(p) for p,q in zip(pp,used)):continue
  G=adjof(physical)
  if not G or witness(G):continue
  for j,S in enumerate(used):
   for x in S:pp[j].remove(x)
  tally['signatures']+=1
  ok=False
  for chosen in product(*T):
   ps=[p[:] for p in pp]
   for (a,b,k),(x,y) in zip(F,chosen):
    ps[a].append(x);ps[b].append(y)
   def canon(x):
    return min(y[i:]+y[:i] for y in (x,x[::-1]) for i in range(len(x)))
   opts=[sorted({canon(o) for o in set(permutations(p))}) for p in ps]
   hit=[]
   for order in product(*opts):
    if mode==5 and tuple(sorted(order[2:]))!=order[2:]:continue
    if mode in (3,4) and order[3]>order[4]:continue
    sw=tuple(sum((p in M[2])!=(q in M[2]) for p,q in zip(o,o[1:]+o[:1])) for M,o in zip(ms,order))
    if sum(sw) not in (12-2*len(F),14-2*len(F)):continue
    if all(next(fan(ms,F,T,chosen,ps,u,sw,order),None) for u in sorted(range(5),key=lambda u:len(ps[u]))):
     other=[(a,b) for a in range(2) for b in range(2,5) if (a,b) not in F0]
     possible=False
     for sz in range(len(other)+1):
      for H in combinations(other,sz):
       if not all(next(fan(ms,F,T,chosen,ps,u,sw,order,[(a,b,None,None) for a,b in H]),None) for u in sorted(range(5),key=lambda u:len(ps[u]))):
        continue
       left=[list(p) for p in ps]
       for (a,b,k),(x,y) in zip(F,chosen):left[a].remove(x);left[b].remove(y)
       for tags0 in product(*(list(product(sorted(set(left[a])),sorted(set(left[b])))) for a,b in H)):
        attach=[(a,b,x,y) for (a,b),(x,y) in zip(H,tags0)]
        cnt=[Counter() for _ in ms]
        ed=physical.copy()
        for a,b,x,y in attach:cnt[a][x]+=1;cnt[b][y]+=1;ed.append((names[a]+x,names[b]+y))
        if any(cnt[u]-Counter(left[u]) for u in range(5)):continue
        G=adjof(ed)
        if not G or witness(G):continue
        if all(next(fan(ms,F,T,chosen,ps,u,sw,order,attach),None) for u in sorted(range(5),key=lambda u:len(ps[u]))):
         hit.append((sw,order,attach))
         possible=True;break
       if possible:break
      if possible:break
     if possible:break
   if not hit:ok=True;break
  if ok:tally['excluded']+=1
  else:tally['residual']+=1;print('residual',i,T,hit,flush=True)
print(i0,mode,tally,flush=True)
