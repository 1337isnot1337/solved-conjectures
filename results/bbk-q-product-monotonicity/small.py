# independent small checks in exact Python integers
import sys
if not __debug__: sys.exit('run without -O, the assertions are part of the check')
from math import gcd,prod
from fractions import Fraction
def ser(a,b,N):
    p=[0]*(N+1); p[0]=1
    for j in range(1,a+1):
        x=2*j+1
        for m in range(x,N+1): p[m]+=p[m-x]
    for j in range(1,a):
        M=2*b+1+2*j
        for m in range(N,M-1,-1): p[m]-=p[m-M]
    return p
neg=[]
# full check over the preperiod and one full period for a<=5, every b up to 2a^2-2a-1 or more
for a in range(2,6):
    L=1
    for j in range(1,a+1): L=L*(2*j+1)//gcd(L,2*j+1)
    for b in range(a,2*a*a+3):
        D=2*(a-1)*(b-1)-3
        p=ser(a,b,max(D,0)+2*L+5)
        if min(p)<0: neg.append((a,b,min(p)))
        # periodicity and reciprocity
        for m in range(max(D,0)+1,max(D,0)+L): assert p[m]==p[m+L]
        if D>0:
            s=lambda m:p[m+L*(-(-(D+1-m)//L))] if m<=D else p[m]
            assert all(p[m]+p[D-m]==s(m) for m in range(D+1))
            c=Fraction(prod(2*b+1+2*j for j in range(1,a)),prod(2*j+1 for j in range(1,a+1)))
            assert Fraction(sum(p[D+1:D+1+L]),L)==c
print("negative cases a<=5:",neg)
assert [x[:2] for x in neg]==[(2,2)]
# lower-half statement and Phi for 6<=a<=9 against exact residue-free bound
for a in range(6,10):
    for b in range(a,a*a+3*a+1,7):
        D=2*(a-1)*(b-1)-3; p=ser(a,b,D//2)
        c=Fraction(prod(2*b+1+2*j for j in range(1,a)),prod(2*j+1 for j in range(1,a+1)))
        assert min(p)>=0 and max(p)<=Fraction(6,10)*c,(a,b)
print("lower half ok")
