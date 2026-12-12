from math import lcm,comb
from itertools import product
import time
def prepare(b,eta,limit):
 # P_i(x) coeff for e_i / product
 a=[1]+[0]*limit
 for j in range(1,b+1):
  if j!=eta:
   for k in range(j,limit+1):a[k]+=a[k-j]
 t=[a]+[[0]*(limit+1) for _ in range((b-1)//2)]
 for j in range(1,b+1):
  for i in range(min(j,len(t)-1),0,-1):
   w=t[i]; y=t[i-1]
   for k in range(j,limit+1):w[k]+=y[k-j]
 return t
def grid(m,e,step):
 b=m-1; l=lcm(*range(1,b+1)); d=lcm(*range(1,b//2+1))
 stride=2 if b%2 or b==4 else 1
 c=e+2*step
 if b%2:c+=1 # c odd -> round to even
 T=prepare(b,e,2*b*(l+b*d+10))
 def h(n,v):
  x=n*b//2-v
  return sum((-1)**i*term[x-i*n] for i,term in enumerate(T) if x>=i*n)
 def val(v,z):
  n=2*v+c+stride*z
  return h(n,v+step if step else n-e-v)-h(n,v)
 def ok(v,z):
  n=2*v+c+stride*z
  if m==4 and (n%4!=0 or step==1 and v%2==0):return False
  return True
 print(m,e,step,l,d,'base',flush=True)
 bad=[(v,z,2*v+c+stride*z,val(v,z)) for v in range(l) for z in range(l) if ok(v,z) and val(v,z)<0]
 print(len(bad),bad[:14],flush=True)
 for a,x in [(l,0),(0,l)]:
  degree=b-3
  # d may need more for v parity and n%4
  t=4 if b==3 else d
  fails=[]
  for v in range(t):
   for z in range(t):
    if not ok(v,z):continue
    F=[[val(v+i*t+a,z+j*t+x)-val(v+i*t,z+j*t) for i in range(degree+1-j)] for j in range(degree+1)]
    for i in range(degree+1):
     row=[r[0] for r in F]
     for j in range(len(row)):
      if row[0]<0:fails.append((v,z,i,j,row[0]))
      row=[y-x for x,y in zip(row,row[1:])]
     F=[[y-x for x,y in zip(r,r[1:])] for r in F[:-1]]
  print('diff',a,x,len(fails),fails[:8],flush=True)
for m in range(4,10):
 for e in ([1,2] if m==5 else [1]):
  for step in {4:[0,1,2,3],5:[0,2]}.get(m,[0,1]):grid(m,e,step)
