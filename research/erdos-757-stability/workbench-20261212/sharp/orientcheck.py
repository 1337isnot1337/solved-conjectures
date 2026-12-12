from delta import degree,bits,cases11,twin
from functools import cache
from collections import Counter
def stars(H):
    m=len(H)
    V=degree(H)
    Z={x:sum(1<<i for i,e in enumerate(H) if e&x) for x in V}
    @cache
    def f(S):
        if not S:return 0,0,0,0,0
        z=S&-S
        a,b,u,c,r=m+1,m+1,0,0,0
        for x in bits(H[z.bit_length()-1]):
            w=Z[x]&S
            U=w
            while U&z:
                p,q,T,C,B=f(S^U)
                p+=1;q+=int(U==z)
                C|=(x if U!=z else 0)
                B|=(x if U.bit_count()>2 else 0)
                if p<a:a,b,u,c,r=p,q,T|x,C,B
                elif p==a:
                    u|=T|x
                    if q<b:b,c,r=q,C,B
                    elif q==b:c|=C;r|=B
                if U==z:break
                U=(U-2*z)&w
        return a,b,u,c,r
    S=(1<<m)-1
    a,b,u,c,r=f(S)
    crit=all(f(S^z)[0]==a-1 for z in bits(S))
    f.cache_clear()
    return a,b,u,c,r,crit
if __name__=='__main__':
    A,B,C,D=Counter(),Counter(),Counter(),Counter()
    L=0
    for n,m,t,E in cases11():
        H=tuple(sorted(sum(1<<v for v in e) for e in E))
        d=degree(H)
        a,b,u,c,r,crit=stars(H)
        assert a==t
        L+=1
        if L%500==0:print(L,flush=True)
        k=m-2*t
        A[crit,k,b]+=1
        if not crit:continue
        assert b==max(0,-k),(H,b,k)
        if k>=0:
            for v,j in d.items():
                if j>=2 and u&v:
                    B[k,j,bool(c&v),bool(r&v)]+=1
                    if not(c&v):C[n,j,min(d.values()),max(d.values()),k,twin(E)]+=1
                    if (not(c&v) and not C.get('first')):
                        C['first']=1
                        print('first',E,v,j,k)
        if k==-1:D[n,max(d.values()),b]+=1
    print('total',A,'use',B,'miss',C,'exception',D)

