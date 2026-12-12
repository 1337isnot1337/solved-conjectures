import numpy as np
from collections import Counter
for n,poly in [(3,11),(4,19),(5,37),(6,67),(7,131),(8,285),(9,529),(10,1033)]:
 N=2**n
 def mul(x,y):
  z=0
  while y:
   if y&1:z^=x
   y>>=1;x*=2
   if x&N:x^=poly
  return z
 E=[1]
 for _ in range(N-2):E.append(mul(E[-1],2))
 def tr(x):
  b=x
  for _ in range(n-1):b=mul(b,b)^x
  return b
 assert len(set(E))==N-1
 arr=np.array([(-1)**tr(x) for x in E])
 i=np.arange(N-1);W=arr[(i[None,:]+i[:,None])%(N-1)]*arr[(-i)%(N-1),None]
 vals=np.linalg.eigvals(W)
 print(n,Counter(Counter(np.round(vals,5)).values()), Counter(np.round(abs(vals),5)).most_common(6),flush=True)
