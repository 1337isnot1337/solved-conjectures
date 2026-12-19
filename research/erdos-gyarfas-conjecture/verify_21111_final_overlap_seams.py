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

from itertools import permutations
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

thick_counts=Counter()
for i,a in enumerate(ys):
    for j,b in enumerate(xs):
        assert not list(pairs(*a,*b,4))
        for tt,ed,p,lab,rt,bad in thick_result(a,b):
            assert not bad
            opposed=xs[:2] if j==2 else xs[2:]
            lg={x for x in p if lab[x]}
            assert all(not list(pairs(ed,p,lg,*other,3)) for other in opposed)
            thick_counts[i,j]+=1
assert thick_counts=={(0,0):3,(0,1):1,(0,2):2,(1,0):1},thick_counts
print('distinct marked modules or genuine short, triple signatures',thick_counts)

early=Counter()
for i,(es,ports,minor) in enumerate(ys):
    for state,ed,ps,pending in triple(es,ports,True):
        if pending:
            assert i==0
            continue
        g=adjof(ed);returns=data(g,ps)
        reduced=normalized_labels(returns,ps)
        assert not list(options(ps,returns,False))
        lab={x for x,k in zip(ps,reduced) if k=='1'}
        assert not list(pairs(ed,ps,lab,*xs[2],3))
        early[i]+=1
assert early=={0:6,1:3,2:1},early
print('mark first absorbed by thick seam',early)

for j,(ed,p,l) in enumerate(xs[:2]):
    g=adjof(ed); ret=data(g,p)
    opts=list(options(p,ret,False))
    assert opts==([('L','Z','literal')] if j==0 else [])
    effective=normalized_labels(ret,p)
    assert sorted(Counter(effective).values())==[1,3]
    single=next(s for s,k in zip(p,effective) if effective.count(k)==1)
    old=next(s for s,k in zip(p,effective) if p.count(s)==1 and s!=single)
    repeated=next(s for s in p if p.count(s)==2)
    for a,b,wanted in [(single,old,2),(single,repeated,2),(old,repeated,4)]:
        pair=next(k for k in ret if set(k)=={a,b})
        assert min(l for l,_ in ret[pair])==wanted
print('the separated marked short module has one further ordinary pair and unchanged shortest turn table')

P=[('L','C'),('C','R'),('L','E'),('E','F'),('F','S'),('R','S')]
Q=[('a','b0'),('b','b0')]
roots=[(P+Q+[('S','a')],'LRabb'),(P+[('S','Z'),('L','g'),('Z','g'),('g','a')]+Q,'RZabb')]
def absorb(ed,ps,i):
    g=adjof(ed);ret=data(g,ps);label=normalized_labels(ret,ps)
    lab={x for x,tr in zip(ps,label) if tr=='1'}
    yield ed,ps,lab
    for a,b,k in options(ps,ret,False):
        z,t='hijklpqrsntxyzdH'[i*2:i*2+2]
        pt=list(ps);pt.remove(a);pt.remove(b)
        yield from absorb(ed+[(a,z),(b,z),(z,t)],''.join(pt)+t+t,i+1)

counts=[]
for ed,ps in roots:
    tt=list(absorb(ed,ps,0))
    counts.append(len(tt))
    for g,p,l in tt:
        assert all(not list(pairs(*a,g,p,l,5)) for a in ys)
assert counts==[5,3],counts
print('merged short modules, possible states',counts,'; no all-parallel terminal')
