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




Q=[('a','s'),('b','s')]
W=[(I+Q+[('A','f'),('B','f'),('f','a')],'AMBabb'),(F+Q+[('M','f'),('T','f'),('f','a')],'ABTabb')]

merged=[z for ed,p in W for z in expand(ed,p,0)]
assert len(merged)==10
from subprocess import check_output,run
from pathlib import Path
from tempfile import TemporaryDirectory
RS=short
def thickstates():
 for core,p,sg,history in merged:
  for T in seam((core,p,sg),RS,3):
   P=list(p);Q=list(RS[1])
   for x,y in T:P.remove(x);Q.remove(y)
   tr={'a':'L','b':'R','c':'z0'}
   cand=core+[(tr[a],tr[b]) for a,b in RS[0]]+[('W',tr[Q[0]])]+[(a,tr[b]) for a,b in T]
   states=list(expand(cand,''.join(P)+'WW',0))
   assert len(states)==1
   yield states[0][:3]
def normalize(m):
 E,p,sg=m
 return tuple(E),tuple(sorted(p)),frozenset(sg)
pre=I+RS[0]+[('A','a'),('B','a'),('M','b')]
cons=(pre+[('b','W')],'ABWW','')
bleaf=list(expand(pre+[('b','e'),('e','z'),('z','f')],'ABeff',0))
assert len(bleaf)==1,bleaf
for i,Y in enumerate(ys):
 assert len(seam(Y,RS,3))==(2 if i==0 else 0)
for M in [*ys,*(a[:3] for a in merged)]:assert not seam(M,RS,4)
assert not seam(RS,RS,3)
T=[{0:normalize(m),2:normalize(RS),3:normalize(RS)} for m in thickstates()]
T +=[{0:normalize(bleaf[0][:3]),2:normalize(RS),3:normalize(RS)}]
T +=[{0:normalize(cons),1:normalize(RS),2:normalize(RS),3:normalize(RS)}]
def ex(ms,cs):
 ed=[(str(j)+a,str(j)+b) for j,g in ms.items() for a,b in g[0]]
 use={r:[] for r in ms}
 for a,b,edges in cs:
  for u,v in edges:
   use[a].append(u);use[b].append(v)
   ed.append((str(a)+u,str(b)+v))
 if any(Counter(U)-Counter(ms[r][1]) for r,U in use.items()):return False
 G=adjof(ed)
 return G is not None and not witness(G)
def canon(x):
 return min(y[i:]+y[:i] for y in (x,x[::-1]) for i in range(len(x)))
def word_opts(ms,ss):
 return {r:sorted({canon(o) for o in set(permutations(ss[r]))}) for r in ms}
def possible(ms,cs,reps):
 ss={r:list(g[1]) for r,g in ms.items()}
 fixed=[]
 for (a,b,edges),rep in zip(cs,reps):
  for x,y in edges:ss[a].remove(x);ss[b].remove(y)
  ss[a].append(rep[0]);ss[b].append(rep[1]);fixed.append((a,b,*rep))
 possible_links={(a,b) for a in ms for b in ms if a<2 and b>=2 and (a,b) not in {(x,y) for x,y,_ in cs}}
 cn={r:Counter() for r in ms}
 for a,b,x,y in fixed:cn[a][x]+=1;cn[b][y]+=1
 T0=6+sum(len(s)-3 for s in ss.values())
 D={r:{x:i for i,x in enumerate(sorted({x for u,v in ms[r][0] for x in (u,v)}))} for r in ms}
 assert all(len(s)<=16 for s in D.values()),D
 def fem(profile,words,center,kept,extra):
  datum=[center,len(ss[center]),(sum(profile.values())-T0)//2,sum(1<<r for r in ss),-1]
  pp={r:list(p) for r,p in ss.items()}
  for a,b,x,y in kept:pp[a].remove(x);pp[b].remove(y)
  for r in range(4):
   if r not in ms:datum += [0,0,0,0,0];continue
   _,p,L=ms[r]
   datum += [sum(1<<D[r][x] for x in L),len(ss[r]),sum(x in L for x in ss[r]),profile[r],len(pp[r]),*[D[r][x] for x in words[r]],*[D[r][x] for x in pp[r]]]
  datum+=[len(kept)]
  for a,b,x,y in kept:datum += [a,b,D[a][x],D[b][y]]
  es=[(16*j+D[j][a],16*j+D[j][b]) for j,m in ms.items() for a,b in m[0]]
  es += [(16*a+D[a][x],16*b+D[b][y]) for a,b,x,y in extra]
  datum += [len(es)]
  for a,b in es:datum += [a,b]
  return int(check_output([NATIVE],input=" ".join(map(str,datum)),text=True))
 ww=word_opts(ms,ss)
 for W in product(*ww.values()):
  words=dict(zip(ww,W))
  profile={r:sum((u in ms[r][2])!=(v in ms[r][2]) for u,v in zip(w,w[1:]+w[:1])) for r,w in words.items()}
  if sum(profile.values())<T0:continue
  for size in range(len(possible_links)+1):
   for extra_links in combinations(sorted(possible_links),size):
    for H in product(*(tuple(product(sorted(set(ss[a])),sorted(set(ss[b])))) for a,b in extra_links)):
     keep=fixed+[(a,b,x,y) for (a,b),(x,y) in zip(extra_links,H)]
     xes=[(a,b,x,y) for a,b,edges in cs for x,y in edges]+keep[len(fixed):]
     pu={r:Counter() for r in ms}
     for a,b,x,y in keep:pu[a][x]+=1;pu[b][y]+=1
     if any(pu[r]-Counter(ss[r]) for r in ms):continue
     if all(fem(profile,words,r,keep,xes) for r in sorted(ms,key=lambda r:len(ss[r]))):
      return keep,words,profile
 return None

def trials(ms,i):
 L=sorted(ms)
 es=tuple((a,b) for a in L for b in L if a<2 and b>=2)
 for a,b in es:
  assert not seam(ms[a],ms[b],3),(a,b,ms[a][1],ms[b][1])
 t=Counter()
 for e in range(len(es)+1):
  for S in combinations(es,e):
   rm=Counter(r for E in S for r in E)
   if any(len(ms[r][1])-rm[r]<3 for r in L):continue
   for tags in product(*(seam(ms[a],ms[b],2) for a,b in S)):
    cs=[(a,b,E) for (a,b),E in zip(S,tags)]
    if not ex(ms,cs):continue
    good=True
    for rr in product(*tags):
     out=possible(ms,cs,rr)
     if out is None:good=False;break
    t['signatures',e]+=1
    if good:
     t['residual',e]+=1
     print("residual",i,cs,out,flush=True)
    else:t['excluded',e]+=1
 if len(ms)==4:
  any4=any(ex(ms,[(a,b,E) for (a,b),E in zip(es,tags)]) for tags in product(*(seam(ms[a],ms[b],2) for a,b in es)))
  assert not any4
  print('orderfour admissible',any4,flush=True)
 return t
from itertools import combinations
H={(i,7+j) for j in range(7) for i in (j%7,(j+1)%7,(j+3)%7)}
N={i:[] for i in range(14)}
for a,b in H:N[a].append(b);N[b].append(a)
maps=[(i,j,k) for i in range(7) for j,k in permutations(N[i],2)]
def cubic(ms):
 out=Counter()
 es=((0,2),(0,3));roots=(0,2,3)
 for tags in product(*(seam(ms[a],ms[b],2) for a,b in es)):
  cs=[(a,b,E) for (a,b),E in zip(es,tags)]
  if not ex(ms,cs):continue
  out['signatures']+=1
  poss=False
  for rr in product(*tags):
   fixed={}
   rest={j:list(ms[j][1]) for j in roots}
   phys=[(str(j)+a,str(j)+b) for j,g in ms.items() for a,b in g[0]]
   for (a,b,E),(u,v) in zip(cs,rr):
    for x,y in E:rest[a].remove(x);rest[b].remove(y);phys.append((str(a)+x,str(b)+y))
    fixed[a,b]=u;fixed[b,a]=v
   open1=False
   for a,b,c in maps:
    z={0:a,2:b,3:c};zz={v:k for k,v in z.items()}
    nbr={j:[v for v in N[z[j]] if v not in zz or (j,zz[v]) not in fixed] for j in roots}
    for P in product(*(set(permutations(rest[j])) for j in roots)):
     attach={(j,w):x for j,p in zip(roots,P) for w,x in zip(nbr[j],p)}
     attach.update({(u,z[v]):x for (u,v),x in fixed.items()})
     Ed=phys.copy()
     for u,v in H:
      if u in zz and v in zz and (zz[u],zz[v]) in fixed:continue
      p=str(zz[u])+attach[zz[u],v] if u in zz else 'v'+str(u)
      q=str(zz[v])+attach[zz[v],u] if v in zz else 'v'+str(v)
      Ed.append((p,q))
     g=adjof(Ed)
     if not g or witness(g):continue
     open1=True
   if not open1:out['raw excluded']+=1;poss=True;break
  if not poss:print('residual',tags,flush=True)
 return out


if __name__=="__main__":
    with TemporaryDirectory() as tmp:
        NATIVE=str(Path(tmp)/"thick_fan")
        run(["g++","-O3","-std=c++17","-o",NATIVE,str(Path(__file__).with_name("five_root_thick_fan.cpp"))],check=True)
        total=Counter()
        for i,ms in enumerate(T):
            for r,M in ms.items():
                u=adjof(M[0]);L=M[2];ret=data(u,M[1])
                assert all({n%4 for n,b in R if b}=={2*((a in L)!=(c in L))} for (a,c),R in ret.items()),M
                assert not list(options(M[1],ret,False)),M
            t=trials(ms,i);total.update(t);print(i,t,flush=True)
        assert total=={('signatures',0):10,('excluded',0):10,('signatures',1):56,('excluded',1):56,('signatures',2):24,('excluded',2):24},total
        print(total)
        z=Counter()
        for i,ms in enumerate(T[:9]):
            t=cubic(ms);z.update(t);print("Heawood",i,t,flush=True)
        assert z=={'signatures':24,'raw excluded':24},z
