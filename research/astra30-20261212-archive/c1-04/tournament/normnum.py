from math import *
exec(open('apexnum.py').read().split('def trial')[0])
def trial(s):
 n=s+1; half=s/2
 p=[1]
 for i in range(2,s+1):p=acc(p,i)
 m=s*(s-1)//2
 R=dif(p,2)
 C=(m+2)//2
 f=factorial(s)
 cap=-R[C]/f
 sig=sqrt(s*(s-1)*(2*s+5)/72)
 bounds=[0]*6
 for k in range(s//2+1):
    r=s-k;p=[1]
    for i in [*range(2,k+1),*range(2,r+1)]:p=acc(p,i)
    d3=max(dif(p,3))
    for u in range(6):
        α=u/10;d=abs((s/2-α*s)*(1-2*k/s))
        pos=int(C+d)
        nu=(1+(k!=r))/n
        md=nu*((-R[pos]*(1-(C+d-pos))-R[pos+1]*(C+d-pos))/f)
        eps=nu*(d3/(factorial(k)*factorial(r)))*sqrt((4*k*r/(s-1))*α*(1-α))
        bounds[u]+=(md-eps)/cap
 print(s,*map(lambda x:round(x,3),bounds),flush=True)
for s in range(14,33):trial(s)
