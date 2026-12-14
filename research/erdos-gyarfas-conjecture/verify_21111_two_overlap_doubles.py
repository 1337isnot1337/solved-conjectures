from itertools import permutations,product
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




from itertools import combinations

INITIAL=[('A','u'),('u','M'),('M','w'),('w','B')]
FIRST=INITIAL+[('A','v'),('B','v'),('v','T')]
SECOND=FIRST+[('M','h'),('T','h'),('h','J')]
MODULES=[(INITIAL,'AABBM','M'),(FIRST,'ABMTT','AB'),(SECOND,'ABJJT','T')]

def signatures(core,sites,minor,hidden):
    out=set()
    for p in combinations(range(5),2):
        for q in combinations([i for i in range(5) if i not in p],2):
            for aa,bb in product(product('ab',repeat=2),product('cd',repeat=2)):
                mp=list(zip([sites[i] for i in p],aa))
                lp=list(zip([sites[j] for j in q],bb))
                for m in (range(2) if hidden else (-1,)):
                    if len({(x in minor)^(a=='b')^(j==m) for j,(x,a) in enumerate(mp)})!=1:
                        continue
                    if len({(x in minor)^(a=='d') for x,a in lp})!=1:
                        continue
                    edges=list(core)+[('a','s'),('b','s'),('c','r'),('d','r')]+lp
                    for j,(x,a) in enumerate(mp):
                        edges+= [(x,'e'),('e','f'),('f',a)] if j==m else [(x,a)]
                    graph=adjof(edges)
                    if not graph or witness(graph):
                        continue
                    rem=next(sites[i] for i in range(5) if i not in p+q)
                    if hidden:
                        out.add((mp[m][0],mp[1-m][0],aa[0]==aa[1],tuple(sorted(x for x,_ in lp)),bb[0]==bb[1],rem))
                    else:
                        out.add((tuple(sorted(x for x,_ in mp)),aa[0]==aa[1],tuple(sorted(x for x,_ in lp)),bb[0]==bb[1],rem))
    return out

for i,(core,sites,minor) in enumerate(MODULES):
    visible=signatures(core,sites,minor,False)
    hidden=signatures(core,sites,minor,True)
    vis_expected=set() if i!=1 else {(('A','T'),False,('B','T'),False,'M'),(('B','T'),False,('A','T'),False,'M')}
    assert visible==vis_expected,(i,visible)
    if i==0:
        assert hidden and all(a in "AB" and b in "AB" and not mp and not lp and "M" in pair and rem in "AB" for a,b,mp,pair,lp,rem in hidden),hidden
    elif i==1:
        assert hidden and all(not lp and sorted(pair)[1]=='T' and pair[0] in "AB" and ((mp and 'T' in (a,b) and any(x in "AB" for x in (a,b)) and rem=='M') or (not mp and set((a,b))==set("MT") and rem in "AB")) for a,b,mp,pair,lp,rem in hidden),hidden
    else:
        assert not hidden,hidden
    print(i,len(visible),len(hidden))
