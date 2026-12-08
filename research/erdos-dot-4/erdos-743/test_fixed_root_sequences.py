"""Exact rooted-family search with root k fixed to label k-1 by symmetry."""
from itertools import permutations, product, combinations
from functools import cache
from sys import argv
from test_full_donor_stars import signature
from test_path_component_matching import shape_reps

def setup(m):
    eidx={e:i for i,e in enumerate(combinations(range(m),2))}
    def ix(a,b):return 1<<eidx[min(a,b),max(a,b)]
    table={};desc={}
    for k in range(2,m+1):
        sets={};ds={}
        for shape in shape_reps(k):
            for r in range(k):
                t=signature(k,shape,r)
                if t in sets:continue
                others=[v for v in range(k) if v!=r]
                masks=set()
                for img in permutations([a for a in range(m) if a!=k-1],k-1):
                    p=dict(zip(others,img));p[r]=k-1
                    masks.add(sum(ix(p[a],p[b]) for a,b in shape))
                sets[t]=tuple(sorted(masks));ds[t]=(shape,r)
        table[k]=sets;desc[k]=ds
    return table,desc

def screen(m):
    table,desc=setup(m)
    all_edges=(1<<(m*(m-1)//2))-1
    @cache
    def search(left,seq):
        if not seq:return left==0
        k=len(seq)+1
        for mask in table[k][seq[0]]:
            if (mask&left)==mask and search(left^mask,seq[1:]):
                return True
        return False
    num=0;first=None
    for i,fam in enumerate(product(*(table[k] for k in range(m,1,-1))),1):
        if not search(all_edges,fam):
            first=tuple(desc[k][t] for k,t in zip(range(m,1,-1),fam))
            assert not search(all_edges,fam)
            print('Rooted failure',m,i,first,flush=True)
            return
        num+=1
        if i%20000==0: search.cache_clear()
    print('All rooted families pack',m,num,search.cache_info(),flush=True)
if __name__=='__main__':
    screen(int(argv[1]) if len(argv)>1 else 7)
