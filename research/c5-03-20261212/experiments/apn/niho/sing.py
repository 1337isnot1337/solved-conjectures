from math import gcd
from collections import Counter
def test(m):
 q=2**m;n=q+1
 # use basis u over field GF(q), u + 1/u = T
 for f in range(q+1,2*q,2):
  exp=[0]*(q*3);log=[-1]*q
  x=1
  for k in range(q-1):
   if log[x]!=-1:break
   log[x]=k;exp[k]=exp[k+q-1]=exp[k+2*q-2]=x
   x<<=1
   if x>=q:x^=f
  else:
   if x==1:break
 def mul(x,y):
  return exp[log[x]+log[y]] if x and y else 0
 def div(x,y):
  assert y
  return exp[log[x]+q-1-log[y]] if x else 0
 for T in exp[:q-1]:
  V=[0,T]
  for i in range(2,n+1):V.append(mul(T,V[i-1])^V[i-2])
  if V[n]==0 and min(V[1:n])>0:break
 A=[0]+[div(V[(i+1)%n]^V[i]^1,V[i]) for i in range(1,n)]
 # G_e(u^k) = (u^k+u^-k)^-1(u^-k+1) + ... = C(x_k)+C(x_ek) where u^k=V[k]/T u + V[k-1]/T
 # (u^-k+1)/V[k]=1/T * (u+V[k+1]/V[k]+T/V[k])
 A=[0]+[div(V[(i+1)%n]^T,V[i]) for i in range(1,n)]
 seen=set();ev=[];flat=[]
 for e in range(2,n//2+1):
  if e in seen or gcd(e*(e+1)*(e-1),n)>1:continue
  seen.update([e,n-e,pow(e,-1,n),n-pow(e,-1,n)])
  hist=Counter(A[k]^A[k*e%n] for k in range(1,n//2+1))
  if not any(h&1 for h in hist.values()):
   ev.append(e)
   if len(set(hist.values()))==1:flat.append((e,q//len(hist)))
 print(m,'passed',len(ev),ev[:55],'flat',flat[:40],len(flat),flush=True)
for m in range(4,17,2):test(m)
