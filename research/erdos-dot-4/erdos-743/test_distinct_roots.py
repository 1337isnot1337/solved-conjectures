"""Enumerate the rooted shapes covered by exact K_m packings."""
from test_full_donor_stars import packings,signature
from test_path_component_matching import shape_reps
from functools import cache
from itertools import product

@cache
def rooted(edges,v):
    vs=sorted({u for e in edges for u in e})
    ren={u:i for i,u in enumerate(vs)}
    return signature(len(vs),[(ren[a],ren[b]) for a,b in edges],ren[v])

def screen(m):
    catalog=[sorted({(s,signature(n,es,v)) for es in shape_reps(n) for v in range(n)
              for s in (signature(n,es),)}) for n in range(m,1,-1)]
    counts=[len(S) for S in catalog]
    unroot={x:es for n in range(m,1,-1) for es in shape_reps(n) for x in (signature(n,es),)}
    remaining={tuple(r for _,r in seq):tuple(s for s,_ in seq) for seq in product(*catalog)}
    initial=len(remaining)
    for count,lower in enumerate(packings(m),1):
        opts=[{v:rooted(es,v) for v in {u for e in es for u in e}} for es in lower]
        def rec(i,spent,seq):
            if i==len(opts):
                remaining.pop(seq,None);return
            for v,r in opts[i].items():
                if not (spent>>v&1):
                    rec(i+1,spent|1<<v,seq+(r,))
        rec(0,0,())
        if not remaining: break
    print('m',m,'families',initial,'packings inspected',count,'not met',len(remaining),'catalog counts',counts)
    for seq,us in sorted(remaining.items())[:5]:
        es=[unroot[s] for s in us]
        rs=[next(v for v in range(k) if rooted(e,v)==r) for k,e,r in zip(range(m,1,-1),es,seq)]
        print('failure',es,'roots',rs)
    rooted.cache_clear()
    return remaining
if __name__=='__main__':
    for m in range(2,7): screen(m)
