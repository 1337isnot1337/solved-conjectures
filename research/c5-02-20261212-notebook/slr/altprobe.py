from makeprobe import *
import os
def warn(N):
 if N<64:K=32
 elif N<80:K=64
 else:K=80
 D0=[q for q in range(N-K//2+1,N+1)if math.gcd(K,q)==1 and 2*(K+q)<=3*N]
 return K,D0
def order(N):
 K,D=warn(N)
 items=[2*K,K,2*N,2*N-2,2*N-4,2*N-6]
 for y in D:
  for z in (y,K-y,y-K//2,y+K//2,K//2-y%int(K//2)):
   items += [2*z]
 items+=[3,5,9,15,45,12,24,48,60,16,8,32,64,80,96,128,160]
 return items+list(range(2,2*N+2,2))[::-1]
def drift(N,T,r,delta=0):
 b=mv(N,T,2,r)
 if delta:
  for v,(a,z)in b.items():
   if v in (2,3,5,9,15,45,12,24,48,60):continue
   if (T=='M' and v in (16,64,128))or (T=='V' and v in(8,32,80,160)):continue
   b[v]=(delta*v/(2*N*N),r)
 return b
if __name__=='__main__':
 import sys
 r=float(os.getenv('RADIUS','.55')); t=int(os.getenv('BAD','0')); budget=int(os.getenv('BUDGET','150')); d=float(os.getenv('DRIFT','0'))
 for N in map(int,sys.argv[1:]):
  T=os.getenv('FMT','M'if N<80 else'V')
  b=drift(N,T,r,d)
  q=[x for x in dict.fromkeys(order(N)) if x in b and (t or x in (128,160) or x not in [2*(N-x)for x in range(6)])]
  for v in q:pack(N,T+'D'+str(d)+'R'+str(r),b,v,budget)

