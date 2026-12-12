from eframe import *
from joint_transfers import free_strings
from collections import defaultdict
import numpy as np

def types(n,maxi=None):
 if n==0: yield ();return
 for i in range(min(maxi or n,n),1,-1):
  for p in types(n-i,i):yield (i,)+p

@cache
def dcycles(tps):
 d=defaultdict(lambda:np.zeros(len(tps)))
 for i,p in enumerate(tps):
  for (s,h),cnt in free_strings(p).items():
   d[s,h][i]+=cnt
 return d

@cache
def joins(tps,S,Y):
 P=np.zeros((S+1,len(tps)))
 for (s,h),v in dcycles(tps).items():
  if 2*s!=S:continue
  c=2*(s-h)
  for i in range(min(Y//2,h)+1):
   for j in range(min(Y//2-i,c)+1):
    P[2*i+j]+=comb(h,i)*comb(c,j)*comb(N//2-h-c,Y//2-i-j)*v
 return P

@cache
def joint(tps,S,Y,L):
 same=0
 if L%2==0:
  same=comb(N//2,S//2)*comb(S//2,L//2)*comb((N-S)//2,(Y-L)//2)
 denom=comb(N,S)*comb(S,L)*comb(N-S,Y-L)
 return (N-1)/denom*(same+(N-2)*joins(tps,S,Y)[L])

@cache
def atoms(tps,h,a,b,l):
 if a>b:return atoms(tps,h,b,a,l).transpose(0,2,1)
 t=(N-h)//3
 P=np.zeros((len(tps),t+1,t+1))
 for i in range(a%2,t+1,2):
  S=a+3*i
  for j in range(b%2,t+1,2):
   Y=b+3*j
   for k in range(max(0,i+j-t),min(i,j)+1):
    P[:,i,j]+=comb(t,i)*comb(i,k)*comb(t-i,j-k)*joint(tps,S,Y,l+3*k)
 return P

@cache
def uncond(types,k):
 if k[0]=='one':return np.ones(len(types))
 if k[0]=='rho':return np.array([p.count(2)*4/N for p in types])
 if k[0]=='mean':
  _,h,i=k;t=(N-h)//3
  y=sum(float(w)*(N-1)*comb(t,j)*comb(N//2,(i[0]+3*j)//2)/comb(N,i[0]+3*j) for j,w in terms(t,i) if (i[0]+3*j)%2==0)
  return np.full(len(types),y)
 _,h,i,j,l=k;assert k[0]=='raw'
 t=(N-h)//3
 M=atoms(types,h,i[0],j[0],l)
 return sum(float(a*b)*M[:,u,v] for u,a in terms(t,i)for v,b in terms(t,j))

