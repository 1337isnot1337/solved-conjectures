from test import *
import itertools
def sat(n):
    P=[(e,b) for e in range(1,1<<n) for b in (0,e)]
    masks={p:sum(1<<x for x in range(1<<n) if x&p[0]==p[1]) for p in P}
    full=(1<<(1<<n))-1
    while True:
        seen=0;F=[]
        rho=random.choice([1.,.8,.55,.25,.15])
        for e in sorted(P,key=lambda e:random.random()*rho**e[0].bit_count()):
            if masks[e]&~seen:
                F.append(e);seen|=masks[e]
            if seen==full:break
        random.shuffle(F);pre=[0]
        for e in F:pre.append(pre[-1]|masks[e])
        S=[];done=0
        for j in reversed(range(len(F))):
            if pre[j]|done!=full:
                S.append(F[j]);done|=masks[F[j]]
        yield sorted(S)
if __name__=='__main__':
 for n in range(3,10):
    gen=sat(n);seen=set()
    for i in range(500):
        F=next(gen)
        A=[(a,b,((c&d)&(x^y)).bit_length()-1) for a,(c,x) in enumerate(F) for b,(d,y) in enumerate(F[:a]) if ((c&d)&(x^y)).bit_count()==1]
        fp=tuple(sorted((e.bit_count(),tuple(sorted(sum(1 for j,k,t in A if t==v and (i==j or i==k)) for v in range(n) if e>>v&1))) for i,(e,x) in enumerate(F)))
        if fp in seen:continue
        seen.add(fp)
        z=lp(n,[e for e,b in F],A)
        if z:print(n,'BAD',F,z,flush=True);break
    else:print(n,'ok',len(seen),flush=True)
