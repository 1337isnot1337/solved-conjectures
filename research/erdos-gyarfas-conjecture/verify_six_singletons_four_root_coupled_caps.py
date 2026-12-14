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

from subprocess import check_output,run
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations, permutations, product
from collections import Counter

def frames(ms,F,art,yports,rnode,yp):
    active=set(ms)
    possible={tuple(sorted((a,b))) for a,b in combinations(sorted(active),2) if a//2!=b//2}
    req={tuple(sorted(e)) for e in F}
    assert req<=possible
    want_double=(0,rnode) in req
    if want_double:
        yd=Counter(yports)-Counter(yp)
        rd=Counter("aabb")-Counter(ms[rnode][1])
        assert sum(yd.values())==sum(rd.values())==1
        u,v=next(iter(yd)),next(iter(rd))
    other=sorted(possible-req)
    for mask in range(1<<len(other)):
        E=sorted(req|{x for i,x in enumerate(other) if (mask>>i)&1})
        for site in product(*(tuple(product(sorted(set(ms[a][1])),sorted(set(ms[b][1])))) for a,b in E)):
            d={r:Counter() for r in ms}
            es=[]
            add=[]
            ok=True
            for (a,b),(x,y) in zip(E,site):
                d[a][x]+=1;d[b][y]+=1
                es.append((a,b,x,y))
                if art not in (a,b):
                    add.append((a,b,x,y))
                    if want_double:
                        if (x==u and y==v) or (((x in ms[0][2])!=(y in ms[rnode][2])) != ((u in ms[0][2])!=(v in ms[rnode][2]))):
                            ok=False
                            break
                        add.append((a,b,u,v))
            if not ok or any(d[r]-Counter(ms[r][1]) for r in ms):continue
            yield es,add

def test(ms,attach,extra,art,SW,center,rot):
    T=6+sum(len(m[1])-3 for m in ms.values())
    D={i:{a:j for j,a in enumerate(sorted({x for e in m[0] for x in e}))} for i,m in ms.items()}
    D[art]={'0':0,'1':1}
    active=sum(1<<r for r in ms)
    data=[center,len(ms[center][1]),(sum(SW)-T)//2,active,art]
    left={r:list(ms[r][1]) for r in ms}
    for a,b,x,y in attach:
        left[a].remove(x);left[b].remove(y)
    for r in range(4):
        if r not in ms:
            data+=[0,0,0,0,0]
            continue
        es,p,s=ms[r]
        data += [sum(1<<D[r][v] for v in s),len(p),sum(x in s for x in p),SW[r],len(left[r]),*[D[r][v] for v in rot[r]],*[D[r][v] for v in left[r]]]
    data += [len(attach)]
    for a,b,x,y in attach:data += [a,b,D[a][x],D[b][y]]
    es=[(16*r+D[r][a],16*r+D[r][b]) for r,m in ms.items() for a,b in m[0]]
    es += [(16*a+D[a][x],16*b+D[b][y]) for a,b,x,y in extra]
    data+=[len(es)]
    for a,b in es:data += [a,b]
    return int(check_output([NATIVE],input=" ".join(map(str,data)),text=True))
def profiles(ms):
    D=[]
    for r in range(4):
        if r not in ms:
            D.append((0,));continue
        _,p,s=ms[r]
        D.append(sorted({sum((x in s)!=(y in s) for x,y in zip(o,o[1:]+o[:1])) for o in set(permutations(p))}))
    T=6+sum(len(m[1])-3 for m in ms.values())
    yield from (a for a in product(*D) if sum(a)>=T)
def positions(y,r,same):
    j=1 if same else 2
    if same:K=[(2,y+r)]
    elif y>r:K=[(3,y-r)]
    elif r>y:K=[(1,r-y)]
    else:K=[(1,0),(3,0)]
    for k,e in K:
        for direct in (0,1) if not same and y<=1 and r==0 else (0,):
            F=[]
            if direct:F.append((0,j))
            ok=True
            for a,l in ((0,2-y),(j,1-r)):
                if l>direct:
                    if a//2==k//2:ok=False;break
                    F.append((a,k))
            if ok:yield j,k,e,F
def canon(x):
    return min(y[i:]+y[:i] for y in (x,x[::-1]) for i in range(len(x)))
def rotations(ms,SW):
    opts={}
    for r,(_,p,s) in ms.items():
        opts[r]=sorted({canon(o) for o in set(permutations(p)) if sum((x in s)!=(y in s) for x,y in zip(o,o[1:]+o[:1]))==SW[r]})
    for a in product(*opts.values()):yield dict(zip(opts,a))

def batch(q,state):
    total=Counter()
    for i,(Y,yports,ybits) in enumerate(ys):
        if i!=state:continue
        for same in (0,1):
         for r in (0,1):
          for j,art,e,F in positions(q,r,same):
           if q==r==e==0:continue
           counts=Counter();pending=[]
           for yp0 in sorted(set(tuple(sorted(p)) for p in combinations(yports,q+3))):
            yp=''.join(yp0)
            rp='aabb' if r else 'aab'
            for b in range((e+3)//2+1):
             cp='0'*(e+3-b)+'1'*b
             ms={0:(Y,yp,ybits),j:(R[0],rp,R[2]),art:([],cp,'1')}
             for SW in profiles(ms):
              counts['profiles']+=1
              for rot in rotations(ms,SW):
               hit=[]
               for attach,extra in frames(ms,F,art,yports,j,yp):
                counts['boundary position trials']+=1
                if all(test(ms,attach,extra,art,SW,z,rot) for z in sorted(ms,key=lambda z:len(ms[z][1]))):
                 hit.append((attach,extra))
               if hit:pending.append((yp,cp,SW,rot,hit));counts['unresolved rotations']+=1
           print(i,q,r,same,art,e,F,dict(counts),pending,flush=True)
           total.update(counts)
    return total

if __name__=="__main__":
    cs=Counter()
    with TemporaryDirectory() as tmp:
        NATIVE=str(Path(tmp)/"cap_coupled_fan")
        run(["g++","-std=c++17","-O3","-o",NATIVE,str(Path(__file__).with_name("four_root_coupled_cap_fan.cpp"))],check=True)
        for q in range(3):
            for i in range(3):cs.update(batch(q,i))
    assert cs["profiles"]==135 and cs["boundary position trials"]>0 and cs["unresolved rotations"]==0,cs
    print(cs)
