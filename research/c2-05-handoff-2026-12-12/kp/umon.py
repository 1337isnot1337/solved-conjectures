from test import *
import itertools
def sat(n,k):
    P=[(e,b) for e in range(1,1<<n) if e.bit_count()==k for b in (0,e)]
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
from pathlib import Path
import json
def test(n,k,nit):
    gen=sat(n,k);cnt=0
    for ii in range(nit):
        F=next(gen); A=[(a,b,((c&d)&(x^y)).bit_length()-1) for a,(c,x) in enumerate(F) for b,(d,y) in enumerate(F[:a]) if ((c&d)&(x^y)).bit_count()==1]
        z=lp(n,[e for e,b in F],A)
        if z:
            cnt+=1
            if cnt==1:print(n,k,'found',ii,len(F),len(A),flush=True);Path(f'w-{n}-{k}').write_text(json.dumps((F,z)))
    print(n,k,'total',cnt,flush=True)
if __name__=='__main__':
 for a in [(6,3),(7,3),(8,3),(8,4),(9,4),(10,4)]:test(*a,120)
