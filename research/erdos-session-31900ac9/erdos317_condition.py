import math,sys
N=int(sys.argv[1])
s=bytearray([1])*(N+1); s[0]=s[1]=0
for i in range(2,int(N**0.5)+1):
    if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
P=[i for i in range(N+1) if s[i]]
worst=0; holds=[]; firstfail_rank=[]
for n in range(5,N+1):
    ps=[p for p in P if p<=n]
    found=False; rank=0
    for p in reversed(ps):
        if 2*p<=n: break
        rank+=1
        m=1; mod=p
        for q in ps:
            if q==p: continue
            e=int(math.log(n)/math.log(q))
            while q**(e+1)<=n: e+=1
            while q**e>n: e-=1
            m=m*pow(q,e,mod)%mod
        if m not in (1,p-1): found=True; break
    if not found: holds.append(n)
    firstfail_rank.append(rank); worst=max(worst,rank)
print("n range 5..",N,": n where every prime p in (n/2,n] has L_n/p = +-1 mod p:",holds)
print("max number of primes (from the top) needed to find a violation:",worst)
