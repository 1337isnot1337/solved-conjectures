from g import *
def F(i,j,k):return g(*norm(i,j,k))if i%2 else g(*norm(j,i,k))
for k in range(1,10):
 ts=[-1]+[T(i,k) for i in range(1,190)]
 D=len(set(range(2*k+3))-set(ts)-{2})
 print(k,'D >=',D)
 for i in range(112,116):
  out=[]
  for j in range(i-2*k-1,i+2*k+2,2):
   r=F(i,j,k)
   if r not in ts:out.append('-'+str(r));continue
   A=[l for l,x in enumerate(ts) if x==r]
   out.append('t'+','.join(str(p-i)for p in A))
  print(i,ts[i],' '.join(out))
