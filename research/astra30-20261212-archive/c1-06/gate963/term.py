from math import log2
def psi(t):
 k=max(1,int(log2(t)))
 return k-1+t/2**k
def terms(a,N=1500):
 m=sum(psi(n/a)/(n*(n-1))for n in range(2,N))+ (log2(N/a)+1.5)/N
 u=(1-a)/16
 l=sum(psi(2+(n-1)/u)/(n*(n-1))for n in range(2,N))+(log2(N/u)+1.5)/N
 return m,l
for i in [1,5,10,12,15,20,25,30,40,50,65,80,95]:
 print(i,*[round(x,4)for x in terms(i/100)])
def hleaf(u,q=2,h=3,N=480):
 t=0
 for n in range(2,N+1):
    if n>h:
       T=sum(2**(-int(q*h*j/n))for j in range(n-1))/u+2*2**(-int(q*h*(n-1)/n))
    else:T=(n-1)/u+2
    t+=psi(T)/(n*(n-1))
 return t+(log2(N/u)+1.5)/N
for u in (1/8,3/32,1/12,1/14,1/16,1/18,1/20,1/24):
 print(u,[round(hleaf(u,2,h),3)for h in range(1,7)])
