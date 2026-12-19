"""Search one-step unmatched extensions of fixed mixed-shape packings."""
from itertools import combinations, permutations, product
from functools import cache
from random import Random
from test_full_donor_stars import signature, tree
from test_path_component_matching import shape_reps
from test_unmatched_path import edge

def label_sig(es):
    ren={v:i for i,v in enumerate(sorted({v for e in es for v in e}))}
    return signature(len(ren),[(ren[u],ren[v]) for u,v in es])

@cache
def donor_masks(m,es,F):
    if not F: return (0,)
    rem=set(es)-set(F)
    adj={v:set() for e in es for v in e}
    for u,v in rem:
        adj[u].add(v); adj[v].add(u)
    todo=set(adj); comps=[]
    while todo:
        first=min(todo); todo.remove(first); seen={first}; stack=[first]
        while stack:
            u=stack.pop()
            for v in adj[u]&todo: todo.remove(v); seen.add(v); stack.append(v)
        comps.append(tuple(sorted(seen)))
    typ=label_sig(es)
    masks=set()
    for i,c in enumerate(comps):
        if len(c)!=1: continue
        for a in product(*(s for j,s in enumerate(comps) if i!=j)):
            if label_sig(rem|{edge(m,v) for v in a})==typ:
                masks.add(sum(1<<v for v in a))
    return tuple(sorted(masks))

@cache
def embeddings(m,s):
    out=[]; seen=set()
    roots={}
    for r in range(m+1): roots.setdefault(signature(m+1,s,r),r)
    for r in roots.values():
        old=[v for v in range(m+1) if v!=r]
        for perm in permutations(range(m)):
            mp=[m]*(m+1)
            for a,b in zip(old,perm): mp[a]=b
            es=tuple(sorted(edge(mp[u],mp[v]) for u,v in s))
            if es in seen: continue
            seen.add(es)
            spent=(1<<m)-1
            top=[]
            for a,b in es:
                if b==m: spent^=1<<a
                else: top.append((a,b))
            out.append((tuple(top),spent,es))
    return out

def find(m,p,s):
    color={e:t for t,es in enumerate(p) for e in es}
    for top,spent,labeled in embeddings(m,s):
        F=[[] for _ in p]
        for e in top: F[color[e]].append(e)
        def choices(i):
            return tuple(b for b in donor_masks(m,p[i],tuple(F[i])) if b&spent==b)
        options=[]
        for i,cut in enumerate(F):
            if not cut: continue
            gs=choices(i)
            if not gs: break
            options.append((i,gs))
        else:
            options.sort(key=lambda i_g:len(i_g[1]))
            def allocate(k,left):
                if k==len(options): return () if left==0 else None
                i,gs=options[k]
                for mask in gs:
                    if mask & left==mask:
                        tail=allocate(k+1,left^mask)
                        if tail is not None: return ((i,mask),)+tail
                return None
            ans=allocate(0,spent)
            if ans is not None: return labeled,ans
    return None

def validate(m,p,s,ans):
    top,assignment=ans
    assert len(top)==m and tree(top) and label_sig(top)==label_sig(s)
    used=set(top); assignment=dict(assignment)
    for t,old in enumerate(p):
        new=(set(old)-set(top))|{edge(m,v) for v in range(m) if assignment.get(t,0)&(1<<v)}
        assert len(old)==len(new) and not used&new and tree(new)
        assert label_sig(old)==label_sig(new)
        used.update(new)
    assert used==set(combinations(range(m+1),2))

def random_packing(m,rng):
    def rec(available,k):
        if k==1: return ()
        xs=list(combinations(available,k-1))
        rng.shuffle(xs)
        for es in xs:
            if tree(es):
                tail=rec(tuple(sorted(set(available)-set(es))),k-1)
                if tail is not None: return (es,)+tail
        return None
    return rec(tuple(combinations(range(m),2)),m)

if __name__=='__main__':
    rng=Random(743)
    for m,count in ((7,30),):
        shapes=shape_reps(m+1)
        for i in range(count):
            p=random_packing(m,rng)
            for s in shapes:
                ans=find(m,p,s)
                if ans is None:
                    print("FAIL",m,i,repr(p),repr(s),len(embeddings(m,s)),flush=True)
                    raise SystemExit
                validate(m,p,s,ans)
            if (i+1)%5==0: print("pass",m,i+1,len(shapes),flush=True)
        print("complete",m,count,len(shapes),flush=True)
