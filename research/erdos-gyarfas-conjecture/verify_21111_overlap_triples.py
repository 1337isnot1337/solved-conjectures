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


base=[('A','u'),('u','M'),('M','v'),('v','B'),('s0','sc'),('s1','sc')]
slots='AABBM'
for marked in (False,True):
 seen=set();cc=Counter()
 for ix in combinations(range(5),3):
  rem=tuple(slots[k] for k in range(5) if k not in ix)
  for single in range(3):
   for mk in (range(3) if marked else (-1,)):
    ts=[(slots[q],'s1' if i==single else 's0',i==mk) for i,q in enumerate(ix)]
    key=(tuple(sorted(ts)),tuple(sorted(rem)))
    if key in seen:continue
    seen.add(key)
    ed=list(base)
    for a,b,m in ts:
     ed.extend([(a,'e'),('e','f'),('f',b)] if m else [(a,b)])
    adj=adjof(ed)
    if adj is None:continue
    cc['cand']+=1
    wi=witness(adj)
    if wi:cc[len(wi)]+=1;continue
    cc['surv']+=1
    print(marked,key,data(adjof(ed+[('s1','Z')]),rem+('Z','Z')))
 print(marked,cc)
 assert (cc['cand'],cc['surv'])==((25,6) if marked else (7,1))
