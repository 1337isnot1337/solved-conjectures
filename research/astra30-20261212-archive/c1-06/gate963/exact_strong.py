from fractions import Fraction as F
def psi(t):
 j=1
 while t>=1<<(j+1):j+=1
 return j-1+t/2**j
def leaf(n,a,h=3,q=2):
 g=(1-a)/16
 if n<=h:return psi((n-1)/g+2)
 W=[F(1,1<<(i*q*h//n)) for i in range(n)]
 return psi(sum(W[:-1])/g+2*W[-1])
def mark(n,a):return psi(1+(n-1)/a)
for a in (F(1,7),F(7,50),F(5,36)):
 for b in [5,6,7,8,9]:
    m=2**b; # leaf T<=32n implies psi<=b+6+j tail  (b+7)/m ; mark T<=8n tail (b+5)/m
    L=sum(leaf(n,a)/(n*(n-1)) for n in range(2,m+1))+F(b+7,m)
    M=1+sum(mark(n,a)/(n*(n-1))for n in range(2,m+1))+F(b+5,m)-F(1,12)
    print(a,b,float(L),float(M),flush=True)
