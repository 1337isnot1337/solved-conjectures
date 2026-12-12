from fractions import Fraction as F
from math import isqrt

def boxes(d, mesh=256):
    e=F(1,d)
    s=F(1,isqrt(d))
    def visit(x,X,u,U,g):
        # x=z/d, u=r/d lie in the indicated intervals.
        if u*u>X*(1-u) or x>U+9*e or X<=F(274,1000):
            return
        a=max(0,(u-X)/2)
        A=(U-x+g*e)/2
        if A<0 or a>(2*U+X-1)/(1+X):
            return
        w=(g*(1+x)+u+x)/(2-u+X)
        W=(g*(1+X)+U+X)/(2-U+x)
        if w>5:
            return
        b=max(0,(1-e-X*W)/(1+W))
        B=min(A,(1-(x-5*e)*w)/(1+w))
        if b>B or (1-a)*(1-b)*(1+X)/(1-U)+F(1,d-1)<=2:
            return
        t=x*x-2*e
        if t>max(B+2*s,A+s+5*e):
            return
        if X-x<=F(1,mesh):
            yield g,x,X,u,U
            return
        m,n=(x+X)/2,(u+U)/2
        for p,q in [(x,m),(m,X)]:
            for v,z in [(u,n),(n,U)]:
                yield from visit(p,q,v,z,g)
    for g in range(10):
        yield from visit(F(1,4),F(3,4),F(0),F(1,2),g)
if __name__=='__main__':
 for d in [6000,4000,3000,2500,2000,1500,1000,500,280]:
    a=list(boxes(d,512))
    print(d,len(a),len(a)*(d/512)**2,tuple(float(x) for x in a[0]) if a else '-',flush=True)
