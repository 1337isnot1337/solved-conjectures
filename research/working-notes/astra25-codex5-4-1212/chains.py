import sys
lim=int(sys.argv[1])
from collections import defaultdict
B=bytearray(b'\1')*(lim+1)
sp={}; large=defaultdict(set)
for p in range(2,lim+1):
 if B[p]:
  for a in range(p,lim+1,p):sp[a]=p
  B[p+p::p]=bytes(lim//p-1)
for q in sp:
 if not B[q] or q%3!=1:continue
 j=2
 while True:
  a=pow(j,(q-1)//3,q)
  if a!=1:break
  j+=1
 r=a if a%2 else q-1-a
 if not B[r] or r==1:continue
 s=q
 while s>r and s<lim:
  large[s].add(r)
  s=sp[s+1]
from collections import Counter
print(Counter(len(x) for x in large.values()))
print(sorted([(s,sorted(x)) for s,x in large.items() if len(x)>=2])[:20])
