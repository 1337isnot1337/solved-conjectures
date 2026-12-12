from derange import *
from math import factorial,isqrt
def E1(n,L,A,H=None):
 d=n-L;h=(L if H is None else H)-1
 f=1;v=0
 for c in range(0,min(d,h)+1):
  if c:
   f*=((h-c+1)/c)*((d/h+c-1)/(d-c+1))
  v+=A[n][L+c]*min(1,f)
 return v/minf(n,L)
def logfmt(z):return '%.2g'%z
if __name__=='__main__':
 import sys
 N=int(sys.argv[1]);a=counts(N)
 for n in [21,22,23,24,26,28,30,32,34,36,38,40,45,50,55,60,70,80,90,100,125,150,175,200,250,300]:
  if n>N:break
  lo=isqrt(n-1)+1
  data={L:E1(n,L,a) for L in range(lo,n+1)}
  err,L=max((e,k) for k,e in data.items() if k<=.6*n)
  print(n,lo,L,logfmt(err),*(logfmt(data[min(n,lo+i)]) for i in [0,1,2,4]),'|',*(logfmt(data[round(n*t/100)]) for t in [45,50,70,80,85,90]),'|',min([n-L for L,w in data.items() if w<1/n/n]+[n]),flush=True)
