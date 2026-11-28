# Union of Erdos-Turan Sidon sets {2pk + (k^2 mod p)} for primes p in a geometric sequence; count rep violations
import sys, math
from collections import Counter
def primes_near(xs):
    out=[]
    for x in xs:
        n=int(x)
        while True:
            if n>1 and all(n%q for q in range(2,int(n**0.5)+1)): out.append(n);break
            n+=1
    return out
ratio=float(sys.argv[1]); p0=int(sys.argv[2]); L=int(sys.argv[3])
ps=primes_near([p0*ratio**i for i in range(L)])
A=set()
for p in ps:
    for k in range(p):
        A.add(2*p*k + (k*k)%p + (2*p*p if False else 0))
A=sorted(A)
r=Counter()
for i,a in enumerate(A):
    for b in A[i:]:
        r[a+b]+=1
viol=sum(1 for v in r.values() if v>=3)
mx=max(r.values())
N=A[-1]
print("primes",ps,"|A|",len(A),"max",N,"ratio |A|/sqrt(N)",len(A)/math.sqrt(N),"maxrep",mx,"#n with r>=3",viol)
for x in [N/2**j for j in range(0,2*L)]:
    c=sum(1 for a in A if a<=x)
    if x>10: print(int(x), c, round(c/math.sqrt(x),3))
