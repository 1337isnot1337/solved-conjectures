from math import *
import sys
def bounds(R=125,dmax=197):
 # array for fixed internal score; x is largest possible block index
 D=[[[0.0]*(R+1)for d in range(dmax)]for c in range(3)]
 # precompute binomial masses exactly
 B0=[1];base=1
 for b in range((dmax+1)//2):
  B=B0;den=base
  for a in range(dmax-2*b):
   tails=[];t=0
   for w in reversed(B):
    t+=w;tails.append(t)
   L=a+2*b
   for d in range(L,min(dmax,2*(a+b))):
    y=tails[a+b-1-d//2]/den
    for c in range(min(2,d-L)+1):
     f=d-L-c
     i=min((2*d-c)//3,2*b+4*f+c,R)
     if D[c][d][i]<y:D[c][d][i]=y
   B=[2*k+j for k,j in zip(B+[0],[0]+B)];den*=3
  B0=[k+2*j for k,j in zip(B0+[0],[0]+B0)];base*=3
 for W in D:
  for d in range(dmax-1,-1,-1):
   for i in range(R,-1,-1):
    if d+1<dmax:W[d][i]=max(W[d][i],W[d+1][i])
    if i<R:W[d][i]=max(W[d][i],W[d][i+1])
 return D
if __name__=='__main__':
 M=bounds(85,146)
 for d in [0,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33]:
  v=list(zip(*(m[d] for m in M)))
  print(d,sum(max(sum(t),3*t[1])for t in v),sum(t[1]*3 for t in v),[round(max(sum(t),3*t[1]),3)for t in v[:8]])
