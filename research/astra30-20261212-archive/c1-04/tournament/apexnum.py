from math import *
from fractions import Fraction
def acc(f,k):
    r=[]
    t=0
    for i in range(len(f)+k-1):
        if i<len(f): t+=f[i]
        if i>=k: t-=f[i-k]
        r.append(t)
    return r
def dif(f,n=1):
    for _ in range(n):f=[x-y for x,y in zip(f+[0],[0]+f)]
    return f
def trial(s):
 n=s+1
 p=[1]
 for i in range(2,n+1):p=acc(p,i)
 m=n*(n-1)//2
 R=dif(p,2)
 C=(m+2)//2
 cap=min(-R[k] for k in range(C,C+(s+1)//2+1))/factorial(n)
 eps=0;neg4=0;eps2=0
 for k in range(s//2+1):
    r=s-k;p=[1]
    for i in [*range(2,k+1),*range(2,r+1)]:p=acc(p,i)
    d3=max(dif(p,3));d4=-min(dif(p,4))
    alpha=(1+(k!=r))/(n*factorial(k)*factorial(r)) if s<150 else 0
    eps+=d3*alpha*sqrt(k*r/(s-1))
    neg4+=d4*alpha*(2*k*r/(s*(s-1)))*((s*s)//4)
    eps2+=d3*alpha*sqrt(4*k*r/(s-1))
 print(s,round(cap*s**4.5,3),round(eps/cap,3)if cap else '-',round(neg4/cap,2)if cap else '-',flush=True)
for s in [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,28,30,32,34,36,40,50,64,80,100]:trial(s)
