from fractions import Fraction as F
U,v,t,h=F(14,15),F(13,10),F(309,500),F(15,16)
r=U**6
b=U**4
N=b*b
T=U**7
u=t*v
assert T<t<U and u*v>1 and 1-u*h*U**3>0 and 1-h*b*v>0
w=1/(1+h*h)
x=w*(1-h*b*v)**2/(1+N*v*v)
y=w*(v+h*b)**2/(v*v+N)
m=(1+N*v*v)/(1+v*v)
n=(v*v+N)/(1+v*v)
l=r*(1-t*U)/(1-t*T)*(t*v*v+U)/(t*v*v+T)
def cubert(z):
    lo,hi=F(0),F(1)
    assert 0<=z<=1
    for _ in range(48):
        a=(lo+hi)/2
        if a**3 < z:lo=a
        else:hi=a
    return lo,hi
a=w+(1-w)*r
L=lambda i:m*x*(1-cubert(x)[i])+n*y*(1-cubert(y+l*(1-y))[i])
R=lambda i:w+(1-w)*N-a*cubert(a)[i]
assert F(7158,1000000)<L(1)<=L(0)<F(7159,1000000) and F(7201,1000000)<R(1)<=R(0)<F(7202,1000000)
for i in (0,1):
    print(float(L(i)),float(R(i)),float(L(i)-R(1-i)))
print([float(j) for j in [r,N,T,x,y,l,m,n]])
