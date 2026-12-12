from itertools import product,combinations_with_replacement as multisets
from collections import Counter
import numpy as np
from scipy.optimize import linprog

def types(r):
    for d in (2,3):
        for b in range(d-r+1):
            for h in range(b+1 if r==1 else 1):
                yield (r,b,d-r-b,h)
C=list(types(1))
E=list(types(2))+list(types(3))

def build(weights=(1,0,0),promote=0):
    a,g,f=weights # Min a*t1+g*dT+f*e3
    def valid(d,b,t,xc,y,z):
        r,B,c,h=t;u=len(xc);D=1+B+c
        if u-1>h:return False
        change=y-(h-(u-1))
        if a>=0:
            ma=a*change+g*(D-d)+f*(b-c)
        else:
            ma=a*(-(h-u+1))+g*(D-d)+f*(b-c)
        if ma<0:return False
        return True
    T={};A=[]
    def pick(t,d=1):
        r,b,c,h=t
        ret=Counter(dict(norm=1,Priv=r,Double=b,Triple=c,Def=3-r-b-c-h*0))
        ret["D2"]=(b-h if r==1 else -b)
        ret["CC"]=h
        ret["P2"]=4*(r==2)
        ret["P3"]=6*(r==3)
        ret["I"]=4*r-8+1.5*b+(2/3)*c
        ret["S"]=3*r-6+b+(1/3)*c
        return ret
    for t in E:T[t]=pick(t)
    for d in (2,3):
        for u,y,z in product(range(d+1),repeat=3):
            b=d-u-y-z
            if b<0:continue
            for xc in multisets(C,u):
                if any(not valid(d,b,t,xc,y,z) for t in xc):continue
                v=Counter(dict(P2=-y,P3=-z,Double=-2*b,I=3-d,S=3-d,CC=-u*(u-1)*.5,nX=1))
                for t in xc:
                    for k,V in pick(t).items():v[k]+=V*.5
                T[d,b,xc,y,z]=v
    return T
def opt(weights,goal='I',show=True):
    T=build(weights)
    def row(k):return np.array([v[k] for v in T.values()])
    res=linprog(row(goal),A_ub=[row('D2'),-row('CC')],b_ub=[0,0],A_eq=[row(i) for i in ['Double','P2','P3','norm']],b_eq=[0,0,0,1],method='highs')
    if show:
        print(weights,goal,round(res.fun,5))
        for a,b in zip(res.x,T):
            if a>1e-7:print(round(a,4),b)
    return res.fun
if __name__=='__main__':
    for w in [(1,0,0),(100,1,10),(100,1,-10),(10,1,100),(10,1,-100),(10,100,-1),(10,100,1)]:opt(w)
