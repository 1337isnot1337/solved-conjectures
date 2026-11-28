import sys, math
from collections import Counter
p=int(sys.argv[1]); K=int(sys.argv[2]); mode=sys.argv[3] if len(sys.argv)>3 else 'plain'
A=set()
for k in range(1,K+1):
    q=p**k
    for t in range(q):
        if mode=='plain': A.add(2*q*t + (t*t)%q)
        elif mode=='shift': A.add(2*q*t + (t*t)%q + 2*q*q)   # push block k to [2q^2, 4q^2)
        elif mode=='odd': A.add(2*q*(t+q) + (t*t)%q)
A=sorted(A)
r=Counter()
for i,a in enumerate(A):
    for b in A[i:]:
        r[a+b]+=1
viol=Counter(v for v in r.values() if v>=3)
N=A[-1]
print(mode,"p",p,"K",K,"|A|",len(A),"max",N,"|A|/sqrt(max)",round(len(A)/math.sqrt(N),3),"maxrep",max(r.values()),"viol",dict(viol))
xs=[N/2**j for j in range(0,4*K) if N/2**j>20]
print([ (int(x), round(sum(1 for a in A if a<=x)/math.sqrt(x),3)) for x in xs])
