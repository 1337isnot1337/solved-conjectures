from delta import *
def tri(H):
 d=degree(H)
 for e,f in combinations(H,2):
    if not(e&f) or d[e&f]!=2:continue
    for g in H:
        if not g&e or not g&f or g&(e&f):continue
        a=e&~(f|g);b=f&~(e|g);c=e&f;z=g&~(e|f)
        if not all(d[x]==2 for x in (a,b,z)):continue
        if any(t&a and t&b or t&c and t&z for t in H):continue
        P,Q=a|b,c|z
        x=max(d)*2
        yield P,Q,F(H+(P|x,Q|x)),twinF(H+(P|x,Q|x))
def expand(A,B,p,q):
 z=1;u=2;v=4
 for _ in range(max(degree(A)).bit_length()):
    B=tuple(x<<1 for x in B);p<<=1;q<<=1
 return tuple(e for e in A if not e&1)+tuple((e&~(p|q)) | bool(e&p)*u | bool(e&q)*v for e in B)
if __name__=='__main__':
 for t,H in list(parts())+list((str(i),A)for i,A in enumerate(TENS)):
    if len(H)==1:continue
    for A in TENS:
        d=degree(H)
        for p,q in combinations(boundary(H),2):
            if not incompatible(H,p,q):continue
            K=expand(A,H,p,q)
            if len(degree(K))!=len(d)+7:raise Exception('bad')
            if any(True for z in tri(K)):
                T=list(tri(K));print('tri',t,T,[label(e) for e in K],flush=True)
                if len(K)>13:break
    covers.cache_clear()
