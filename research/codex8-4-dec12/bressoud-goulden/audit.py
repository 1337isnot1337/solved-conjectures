from check_common import tables, gaussian
from math import comb
a=0
for b in range(3,9):
 last=0;arr=[1]*(b+1)
 width=comb(1001+b,b).bit_length()+1
 mask=(1<<width)-1
 P={e:tables(b,e,b*501)for e in ([1,2] if b==4 else [1])}
 for n in range(1,1002):
  for i in range(1,b+1):arr[i]+=arr[i-1]<<(width*n)
  if b*n%2 or (n>30 and n not in [97,99,100,101,102,105,111,127,128,225,299,502,840,999,1000,1001]):continue
  c=b*n//2
  for e,t in P.items():
   if b==4 and e!=(2-n%2):continue
   for v in range(n-e+1):
    k=c-v
    h=((arr[b]>>(k*width))&mask)-((arr[b]>>((k-e)*width))&mask)
    s=sum(row[k-r*n] for r,row in enumerate(t) if k>=r*n)
    assert s==h,(b,n,e,v,s,h)
    a+=1
print(a,'central differences agree with q-Pascal recursion')
