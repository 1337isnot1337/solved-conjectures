from fractions import Fraction as Q
from itertools import combinations,product
from math import perm,factorial
a,b,c,d=Q(-2,5),Q(1,2),Q(1,2),Q(11,20)
A=[[a,b],[c,d]]
f=[a+b,c+d]
g=[a+c,b+d]
U=a+b+c+d
def pad(m):
 D=[Q(0)]*(m+3)
 for s,t in product(range(3),repeat=2):
  for S in combinations(range(2),s):
   for T in combinations(range(2),t):
    h=[1]+[0]*2
    for i,j in product(range(2),repeat=2):
     if i not in S and j not in T:h[1]+=A[i][j]
    if s+t==0:h[2]=a*d+b*c
    for i in S:h=[-x*f[i] for x in h]
    for i in T:h=[-x*g[i] for x in h]
    for k in range(m-max(s,t)+1):
     x=Q(perm(m,s+k)*perm(m,t+k),factorial(k)*m**(s+t+2*k))*U**k
     for i,H in enumerate(h):
      if H:D[i+s+t+k]+=x*H
 return sum(i*w for i,w in enumerate(D)),sum(D)
for m in (58,60,70,80,100,130,200):
 r=Q(77,80)+2*sum(q*q for q in f)/m+U*U/m**2
 y,q=pad(m);print(m,float(y),float(q),float(r),float(y/q),len(str(y)))
