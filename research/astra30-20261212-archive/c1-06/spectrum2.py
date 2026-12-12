from math import gcd,isqrt
from collections import Counter
from time import time

def multiplicities(n,d,h,b,c):
    t=b+c-d
    # nontrivial cubic z^3 + A z^2 + B z + C
    A=2-h+t; B=(2-h)*t - (d-1)-b; C=-(d-1)*t-b
    def P(x):
        return ((x+A)*x+B)*x+C
    def root(lo,hi,sign):
        while lo<hi:
            x=(lo+hi)//2
            if sign*P(x)<0:lo=x+1
            else:hi=x
        return lo if P(lo)==0 else None
    # P(-t)>0; P(-1)<0; P(d)>0
    assert P(-d)<=0 and P(-t)>0 and P(-1)<0 and P(d)>0
    roots=[x for x in [root(-d,-t,1),root(-t,-1,-1),root(-1,d,1)] if x is not None]
    if not roots:return
    mult=[]
    for x in roots:
        R=A+x; S=B+x*R
        m,r=divmod(n*(d+S)-(d*d+R*d+S),x*x+R*x+S)
        if r or m<1:return
        mult.append((x,m))
    if len(mult)==1:
        x,m=mult[0]
        b,r=divmod(n-1-m,2)
        if r or b<1 or d+x*m-b*(A+x):return
    else:
        assert len(mult)==3
        assert sum(m for x,m in mult)==n-1
        assert d+sum(m*x for x,m in mult)==0
    return mult

def run(D):
    start=time()
    counts=Counter()
    for d in range(3,D):
        for h in range(1,5):
            if d%h or d==h:continue
            k2=d*(d-h)
            base=1+d+k2
            for c in range((d+1)//2,d+1):
                step=c//gcd(k2,c)
                lower=(2*d*d+1-base)*c
                first=(lower+k2*step-1)//(k2*step)*step
                for b in range(first,d,step):
                    n=base+k2*b//c
                    assert n>2*d*d and c* (n-base)==k2*b
                    counts["screen"]+=1
                    t=b+c-d
                    assert t>=1
                    if t==1:
                        print("t=1",d,h,b,c,n,flush=True);continue
                    floor=max(t,(d-c)**2//c)
                    # integer lower bound on -theta
                    if floor*h>d:continue
                    w=max(0,floor*(floor+h-1)-d)
                    if (d//2)*(k2+(d-h)*floor*floor+w*w)>n*k2:continue
                    counts["pre"]+=1
                    M=multiplicities(n,d,h,b,c)
                    if not M:continue
                    print("PASS",n,d,h,b,c,M,flush=True)
                    counts["pass"]+=1
    print(counts,time()-start)
if __name__=='__main__':run(2500)

