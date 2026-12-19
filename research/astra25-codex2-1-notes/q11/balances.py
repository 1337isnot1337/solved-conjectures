from g import *
from collections import Counter
def F(i,j,k):return g(*norm(i,j,k))if i%2 else g(*norm(j,i,k))
def bb(i,k):
 r=T(i,k)
 I=range(1+i%2,i+2*k+3,2)
 lower=[j for j in I if F(i,j,k)<r]
 earlier=[j for j in range(1+i%2,i,2) if not any(F(h,j,k)==r for h in range(2-i%2,i,2))]
 rev=[h for h in range(2-i%2,i,2) if not any(F(h,j,k)==r for j in I)]
 vertical=[j for j in I if any(F(i,j,t)==r for t in range(k))]
 return i,r,len(lower),len(earlier),len(rev),len(vertical)
for k in range(2,12):
 i0=min(range(k+1,k+104),key=lambda i:T(i,k))
 print(k,bb(i0,k),[bb(i,k) for i in range(70,76)])
