from check_thirty_three import *
from gclaw import hard_groups

def ks():
    # enumerate 5 triples on 8 points each family has n=8 used by triple(s).
    # order edges by support growth, factoring under S8.
    def rec(H,n):
        if len(H)==5:
            if n==8 and covers(H)[0]==3:
                yield H
            return
        # order edge tuple by its point labels
        for e in combinations(range(n+min(3,8-n)),3):
            m=max(n,e[-1]+1)
            if not set(range(n,m))<=set(e) or 8-m>3*(4-len(H)):continue
            if H and e<=tuple(x.bit_length()-1 for x in bits(H[-1])):continue
            f=sum(1<<x for x in e)
            if allowed(H+(f,)):yield from rec(H+(f,),m)
    yield from rec((),0)
    
def tan(K):
    s=sum(1<<i for i in range(8,11))
    H=K+(s,)
    D=degree(H)
    C=sum(boundary(H))
    W=sum(x for x in D if D[x]==1)
    if not all(any(c&x for c in covers(K)[1]) for x in degree(K)):return
    v=1<<11
    G=sorted(hard_groups(H),key=lambda g:g[0])
    # actually no need to test groups unless at least one mixed
    def rec(i,L,r,j,G0):
        if i==3:
            if r: return
            yield L
            return
        p=1<<(12+i)
        for a,b,c in G0[j:]:
            if (a|b|c)&~r:continue
            z=L+(a|v|p,b|p,c|p)
            if not allowed(z):continue
            # next must use different singleton
            yield from rec(i+1,z,r&~((a|b|c)&~W if i==0 else 0),0,[g for g in G0 if g[0]>a])
    # revised
    def ex(i,L,g,need,twice):
        for a,b,c in G:
            if a<=g or (a|b|c)&~need:continue
            n=(a|b|c)
            p=1<<(12+i)
            z=L+(a|v|p,b|p,c|p)
            if not allowed(z):continue
            if i==2:
                yield z
            else:
                yield from ex(i+1,z,a,need&~(n&~twice),twice&~n)
    yield from ex(0,H,0,C,W)
if __name__=='__main__':
 A=list(ks())
 print(len(A),Counter(tuple(sorted(degree(K).values())) for K in A),flush=True)
 N=Counter()
 for K in A:
    for H in tan(K):
        t=covers(H)[0];N[t]+=1
        assert t<=6,H
    covers.cache_clear()
 print(N)
