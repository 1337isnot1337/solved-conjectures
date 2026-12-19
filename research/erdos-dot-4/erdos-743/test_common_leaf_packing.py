"""Screen the common-leaf strengthening, not the Tree Packing Conjecture."""
from itertools import product
from functools import cache
from test_full_donor_stars import packings,signature
from test_path_component_matching import shape_reps

@cache
def extension(m,edges,v):
    ren={u:i for i,u in enumerate(sorted({u for e in edges for u in e}))}
    es=tuple((ren[a],ren[b]) for a,b in edges)+((ren[v],len(ren)),)
    return signature(len(ren)+1,es)

def screen(n):
    m=n-1
    shape_sets=[sorted({signature(k,s) for s in shape_reps(k)}) for k in range(n,2,-1)]
    all_sequences=set(product(*shape_sets))
    remaining=set(all_sequences)
    for count,lower in enumerate(packings(m),1):
        opts=[]
        for es in lower:
            opts.append({v:extension(m,es,v) for v in sorted({u for e in es for u in e})})
        def rec(i,spent,sofar):
            if i==len(opts):
                # T2 gets x and the sole unused old label, assigned to its T1.
                remaining.discard(sofar)
                return
            for v,sig in opts[i].items():
                if spent>>v&1==0:
                    rec(i+1,spent|1<<v,sofar+(sig,))
        rec(0,0,())
        if not remaining: break
    print(n,len(all_sequences),count,len(remaining),sorted(remaining)[:3],flush=True)
    extension.cache_clear()
    return remaining

if __name__=='__main__':
    for n in range(3,8):
        screen(n)
