from math import gcd
from collections import Counter
for m in range(4,15,2):
 q=2**m;n=q+1;seen=set()
 cs=[];z=Counter();ns=Counter();jumps=Counter()
 for e in range(2,n//2+1):
  if e in seen or gcd(e*(e+1)*(e-1),n)>1:continue
  seen.update([e,n-e,pow(e,-1,n),n-pow(e,-1,n)])
  c=Counter(a^((a+1)*e%n-1) for a in range(q//2))
  z[c[e-1]]+=1
  mins=min(c.values());ns[mins]+=1
  if c[e-1]>1 and mins==1:
   h=next(a for a in range(q//2) if c[a^((a+1)*e%n-1)]==1)
   jumps[h]+=1
   if m<=10 and len(cs)<10:cs.append((e,e-1,c[e-1],h))
  if mins>1 and e.bit_count()>1 and pow(e,-1,n).bit_count()>1 and (n-pow(e,-1,n)).bit_count()>1:print('missing',m,e,c[e-1],mins)
 print(m,'C0',z,'min',ns,'jumps',jumps.most_common(10),'maxj',max(jumps,default=-1),cs,flush=True)
