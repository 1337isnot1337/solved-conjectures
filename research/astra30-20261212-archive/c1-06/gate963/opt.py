from fractions import Fraction as F
def calc(q,h,m):
 u=0.
 for n in range(2,m+1):
    lam=q*h if n>h else 0
    def w(x):
        t=int(x)
        return (1-(x-t)/2)*2**-t
    a=2*(sum(w(j*lam/n) for j in range(n))-w(lam))
    s=1
    while a>2**(s+1):s+=1
    u+=(s-1+a/2**s)/(n*(n-1))
 return u+((m.bit_length()-1)+3)/m
for q in [1,2,3,4,5]:
 print(q,[[i,round(calc(q,i,128),6), round(calc(q,i,512),6)] for i in range(2,7)])
