from check_thirty_three import *
def info(H,detail=False):
    D=degree(H)
    W=boundary(H)
    P=[(p,q) for p,q in combinations(W,2) if incompatible(H,p,q)]
    inc=Counter(p for e in P for p in e)
    z=lambda v:(D[v],inc[v])
    U=set(inc)
    if detail:
        print('L,[d1,d2]',[v.bit_length()-1 for v in W if D[v]==1],[[v.bit_length()-1 for v in e] for e in P])
    return sum(D[p]==1 for p in W),tuple(sorted(tuple(sorted((z(p),z(q)))) for p,q in P))
if __name__=='__main__':
 a=Counter()
 for t,H in [('T',g) for g in TENS]+list(parts()):
    a[t,info(H)]+=1
    if a[t,info(H)]==1:print(t,' '.join('.'.join(str(v.bit_length()-1) for v in bits(e)) for e in H));info(H,True)
    covers.cache_clear()
 for k,v in a.items(): print(k,v)
