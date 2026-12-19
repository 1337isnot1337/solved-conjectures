"""Find a strict gain over child-spoke assignment for a fixed top labeling."""
from itertools import combinations, product
from random import Random
from test_cycle_pair_repair import data,edge
from test_path_component_matching import shape_reps

def options_for(c,cut):
    if not cut:
        return ((),)
    if len(cut)==1:
        return ((tuple(cut[0]),),)
    loc=[i for i,(a,b) in enumerate(zip(c,c[1:])) if edge(a,b) in cut]
    assert len(loc)==2
    i,j=loc
    slots=((c[i+1],c[j]),(c[j+1],c[i]))
    extra=tuple((t,t) for s,t in (slots,slots[::-1]) if s[0]==s[1])
    return (slots,)+extra

def gadget_rows(cs,cut,forbidden):
    rows=[]
    for i,(c,bag) in enumerate(zip(cs,cut)):
        opts=options_for(c,bag)
        if len(opts)==1:
            rows.extend((i,set(ab)-forbidden) for ab in opts[0])
        else:
            # Either two of the three labels: both slots see the union.
            labels=set().union(*opts[0])-forbidden
            rows.extend(((i,labels),(i,labels)))
    return rows

def match(rows,count):
    slots_by_label={}
    def aug(j,seen):
        for v in sorted(rows[j][1]-seen):
            seen.add(v)
            if v not in slots_by_label or aug(slots_by_label[v],seen):
                slots_by_label[v]=j
                return True
        return False
    if all(aug(j,set()) for j in range(len(rows))):
        out=[[] for _ in range(count)]
        for v,j in sorted(slots_by_label.items()):
            out[rows[j][0]].append(v)
        return out
    return None

def assignment(cs,cut,forbidden):
    return match(gadget_rows(cs,cut,forbidden),len(cs))

def branched_assignment(cs,cut,forbidden):
    for picked in product(*(options_for(c,bag) for c,bag in zip(cs,cut))):
        rows=[(i,set(ab)-forbidden) for i,bag in enumerate(picked) for ab in bag]
        ans=match(rows,len(cs))
        if ans is not None:
            return ans
    return None

def compress(cs,cut,forbidden):
    m=len(cs[0])-1
    par=list(range(m))
    def root(v):
        while par[v]!=v:
            par[v]=par[par[v]]
            v=par[v]
        return v
    fixed=[]; wedges=[]
    for i,(c,bag) in enumerate(zip(cs,cut)):
        opts=options_for(c,bag)
        if len(opts)==1:
            for a,b in opts[0]:
                fixed.append((a,b))
                par[root(a)]=root(b)
        else:
            wedges.append((i,set().union(*opts[0])))
    from collections import Counter
    sizes=Counter(root(v) for v in range(m))
    edges=Counter(root(a) for a,_ in fixed)
    ban=Counter(root(v) for v in forbidden)
    free=set()
    for z,v in sizes.items():
        e=edges[z];a=ban[z]
        if e+a>v: return False
        if e+a<v:
            assert e==v-1 and a==0
            free.add(z)
    rows=[]
    for i,labels in wedges:
        eligible={root(v) for v in labels if root(v) in free}
        rows.extend(((i,eligible),(i,eligible)))
    assert len(rows)==len(free)
    return match(rows,len(cs)) is not None

def equivalence():
    rng=Random(743091)
    trials=ok=discards=0
    for n in (4,6,8,10,12,14,16):
        m=n-1;cs,rgb=data(m)
        # Draw uniform Prüfer words, then test random top shapes/labelings.
        for j in range(1000):
            code=[rng.randrange(n) for _ in range(n-2)]
            deg=[1]*n
            for v in code: deg[v]+=1
            es=[]
            for v in code:
                u=deg.index(1)
                es.append(edge(u,v))
                deg[u]-=1;deg[v]-=1
            a,b=(i for i,d in enumerate(deg) if d==1)
            es.append((a,b))
            cut=[[] for _ in cs]
            banned={a for a,b in es if b==m}
            for a,b in es:
                if b!=m: cut[rgb[a,b][0]].append((a,b))
            if max(map(len,cut))>2:
                discards+=1;continue
            forward=assignment(cs,cut,banned) is not None
            assert forward==(branched_assignment(cs,cut,banned) is not None)==compress(cs,cut,banned)
            trials+=1;ok+=forward
    print('Matching, total branch search and compressed test agree:',trials,'eligible;',ok,'feasible;',discards,'over cap.')

def find():
    rng=Random(74309)
    for n in (6,8,10,12):
        m=n-1
        cs,rgb=data(m)
        for g in shape_reps(n):
            for _ in range(75):
                labs=list(range(n));rng.shuffle(labs)
                es=sorted(edge(labs[a],labs[b]) for a,b in g)
                top={a for a,b in es if b==m}
                adj=[set() for _ in labs]
                for a,b in es:
                    adj[a].add(b)
                    adj[b].add(a)
                todo=[(m,-1)]
                cut=[[] for _ in cs];oriented=[[] for _ in cs]
                while todo:
                    a,p=todo.pop()
                    for b in sorted(adj[a]-{p}):
                        todo.append((b,a))
                        if a!=m:
                            i,s=rgb[a,b]
                            cut[i].append(edge(a,b))
                            oriented[i].append((a,b,s))
                if max(map(len,cut))>2: continue
                if not any(len(bag)==2 and bag[0][2]!=bag[1][2] and
                    len(set(bag[0][:2]+bag[1][:2]))==4 for bag in oriented):
                    continue
                linked=assignment(cs,cut,top)
                if linked is None: continue
                # Rebuild each modified cycle or path directly.
                accounting=set(es)
                for c,bag,ends in zip(cs,cut,linked):
                    rem={edge(a,b) for a,b in zip(c,c[1:])}-set(bag)
                    rebuilt=rem|{(v,m) for v in ends}
                    assert accounting.isdisjoint(rebuilt)
                    accounting|=rebuilt
                    graph={v:set() for e in rebuilt for v in e}
                    for a,b in rebuilt:
                        graph[a].add(b);graph[b].add(a)
                    assert max(map(len,graph.values()))<=2
                    seen=set(); todo=[min(graph)]
                    while todo:
                        a=todo.pop()
                        if a in seen: continue
                        seen.add(a);todo.extend(graph[a]-seen)
                    assert seen==set(graph)
                    assert len(rebuilt)==m
                assert accounting==set(combinations(range(n),2))
                return n,es,oriented,linked
    raise AssertionError('No gain found')
if __name__=='__main__':
    equivalence()
    n,es,arcs,slots=find()
    print('n',n,'top',es)
    print('oriented cuts',arcs,'replacement labels',slots)
