import sys, random
import numpy as np
M=2_100_000
spf=np.zeros(M+1,dtype=np.int32)
for p in range(2,M+1):
    if spf[p]==0:
        spf[p:M+1:p][spf[p:M+1:p]==0]=p
spf=spf.tolist()
def primes_of(m):
    s=[]
    while m>1:
        p=spf[m]; s.append(p)
        while m%p==0: m//=p
    return s
def run(n):
    used=set(primes_of(n))  # a_0=0 version
    tot=rough=prop=0.0
    for a in range(1,n):
        ps=primes_of(n-a)
        if any(p in used for p in ps): continue
        used.update(ps)
        if ps and min(ps)<=a: prop+=1/a
        else: rough+=1/a
        tot+=1/a
    return tot,rough,prop
random.seed(1)
for N in [10**3,10**4,10**5,10**6,2*10**6]:
    ns=[random.randint(N//2,N) for _ in range(6 if N<=10**5 else 3)]
    import math
    # include a primorial-multiple near N
    P=1;q=2
    while P*q<=N:
        if all(q%d for d in range(2,int(q**.5)+1)): P*=q
        q+=1
    ns.append(P*(N//P))
    for n in ns:
        t,r,p=run(n)
        print(N,n,'tot=%.3f rough=%.3f proper=%.3f loglogn=%.3f'%(t,r,p,math.log(math.log(n))))
