from math import gcd
from collections import Counter
for m in range(4,13,2):
 q=2**m;n=q+1;seen=set();stats=[]
 for e in range(2,q//2+1):
  if e in seen or gcd(e*(e-1)*(e+1),n)>1:continue
  seen.update([e,n-e,pow(e,-1,n),n-pow(e,-1,n)])
  r=(e+1)*pow(e-1,-1,n)%n
  if r%2:r=n-r
  h=Counter(i^((i+1)*e%n-1) for i in range(q//2))
  s=sum(x*x for x in h.values())/q
  freq=Counter(h.values())
  pat="e" if e.bit_count()==1 else ("r" if r.bit_count()==1 else "-")
  stats.append((s,e,r,freq[1],freq[2],len(h),max(h.values()),pat))
 print(m,len(stats),sum(s[0]>=1 for s in stats),sum(s[0]>1.01 and s[-1]=="-" for s in stats))
 print(sorted(stats,reverse=True)[:8])
 print("best",sorted((s[3],s[1],s[2],s[5]) for s in stats if s[-1]=="-")[:6],flush=True)
