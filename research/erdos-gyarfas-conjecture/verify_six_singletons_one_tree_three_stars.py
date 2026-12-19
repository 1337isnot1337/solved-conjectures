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
summary=Counter()
samples={}
def masks(i,e):
    for p in product(range(4),repeat=6):
        a=p.count(3);b=p.count(1)+p.count(2)
        if a>i or b>3-i or i-a>e*(e-1)//2:continue
        yield p
for xc,xp,xs,h in paths+claws:
 for o in sorted(set(permutations(xp))):
    if o!=min(o[j:]+o[:j] for j in range(6)):continue
    sw=[int((o[k] in xs) != (o[(k+1)%6] in xs)) for k in range(6)]
    g=sum(sw)
    for i in range(4):
        surplus=(g+6+2*i-12)//2
        if surplus not in (0,1,2,3):continue
        for p in masks(i,surplus):
            needs=[sw[j]+(p[j]&1)+((p[(j+1)%6]>>1)&1) for j in range(6)]
            if sum(q>=2 for q in needs)>surplus:continue
            A=xc[:];L=[];R=[]
            for j,m in enumerate(p):
                w='N'+str(j);A.append((o[j],w))
                if m:
                    c='Lc'+str(j);v='L'+str(j)
                    A.extend(((w,c),(c,v)))
                else:v=w
                L.append(v if (m&2) else w);R.append(v if (m&1) else w)
            from itertools import combinations_with_replacement
            outside=int(p.count(3)<i)
            cap=surplus-outside
            vec=[tuple(a.count(j) for j in range(6)) for n in range(cap+1) for a in combinations_with_replacement(range(6),n)]
            if outside:vec=[v for v in vec if max(v)<=1 or surplus==3]
            for e in vec:
                if any(m>1+2*f for m,f in zip(needs,e)):continue
                E=A[:]
                for j in range(6):
                    n=4+4*e[j]-2*needs[j]
                    arc=[R[j]]+[f'q{j}-{k}' for k in range(n-1)]+[L[(j+1)%6]]
                    E+=list(zip(arc,arc[1:]))
                w=witness(adjof(E));key=(g,i)
                summary[key, 'bad' if not w else len(w)]+=1
                if not w:samples.setdefault(key,(''.join(o),p,e))
assert not samples and sum(summary.values())==1286,(summary,samples)
print(summary)
