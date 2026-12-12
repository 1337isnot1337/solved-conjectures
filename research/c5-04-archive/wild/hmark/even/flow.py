from eframe import *
from hull import seven

def flow(model,limit):
 states={7:[sum(variable("7state",q,*r) for r in rows) for q,rows in seven().items()]}
 for h in range(10,min(limit,N-3)+1,3):
    x=model.levels[h]
    m=x.moment
    p=x.p
    raw=x.raw
    C=(4,"B")
    J=(4,"U")
    t=(N-h)//3
    n=h-3
    P=[variable("nk",h,k)for k in range(h+1)]
    model.ge(*P)
    states[h]=P
    model.eq(sum(P)-p,sum(F(h-k,h)*v for k,v in enumerate(P))-x.avg(S),
            sum(F((h-k)*(h-k-1),h*(h-1))*v for k,v in enumerate(P))-m(S,S,0))
    if h==N-3:
       ps=[3*(rho-delta),3*(3*delta-2*rho),one-6*delta+3*rho]
       model.eq(*(P[h-j]-ps[j-1]for j in (1,2,3)))
    hits=Form()
    loseInside=Form()
    killed=Form()
    d2=Form()
    tails=Form()
    hitD=Form()
    used=Form()
    insideD=Form()
    z0=[Form() for j in range(n+1)]
    for k,v in enumerate(P):
        shoot=Form()
        touched=Form()
        counts=[((0,)*0)for _ in range(4)]
        B4=[Form()for _ in range(5)]
        for r in range(4):
            y=k-r
            if not(0<=y<=n) or r>k or 3-r>h-k:continue
            base=F(comb(k,r)*comb(h-k,3-r),comb(h,3))*v
            H=variable("kill",h,k,r)
            model.ge(H)
            counts[r]=base
            allq=[variable("flow",h,k,r,z)for z in range(y+1)]
            model.ge(*allq)
            model.eq(sum(allq)+H-base)
            hits+=y*H
            loseInside+=r*H
            for z,w in enumerate(allq):z0[z]+=w
            d=combine(allq,[y-z for z in range(y+1)])
            lost=variable("dLost",h,k,r)if y else Form()
            model.ge(lost,y*H-lost)
            B4[r+1]=d+lost
            hitD+=lost
            killed+=d+lost
            d2+=combine(allq,[(y-z)*(y-z-1)for z in range(y+1)])
            tails+=combine(allq,[max(0,y-z-3) for z in range(y+1)])
            shoot+=y*H+d
            touched+=y*H
        if h-k>=4:
            B4[0]=variable("only",h,k)
            model.ge(B4[0],F(comb(h-k,4),comb(h,3))*v-B4[0])
        used+=B4[0]*4+sum(F(4,j)*B4[j]for j in range(1,5))
        insideD+=sum((j-1)*B4[j]for j in range(1,5))
        if h==10:model.ge(shoot-F(k*28,comb(10,3))*v)
    model.eq(*(a-b for a,b in zip(z0,states[n])))
    model.eq(loseInside-3*(x.avg(B)-m(S,B,1)),hits-n*(x.avg(B)-m(S,B,0)),
             killed-n*(x.avg(C)-m(S,C,1)),used-n*x.avg(C))
    model.ge(n*m(B,C,3)-hitD,n*(n-1)*m(C,C,3)-d2,
             raw(I,J,0)*n-n*density*one-tails)
 return states

