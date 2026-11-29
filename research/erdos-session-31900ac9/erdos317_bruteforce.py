import math, itertools
from functools import reduce
def lcm_upto(n): return reduce(lambda a,b: a*b//math.gcd(a,b), range(1,n+1), 1)
def primes_upto(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
# 1) brute force: which n<=22 admit delta in {-1,0,1}^n with sum delta_k/k = +-1/L_n ?
for n in range(2,19):
    L=lcm_upto(n); w=[L//k for k in range(1,n+1)]
    # meet in the middle on achievable values of sum delta_k*w_k equal to +-1
    h=n//2; A=w[:h]; B=w[h:]
    left={}
    for d in itertools.product((-1,0,1),repeat=len(A)): left[sum(x*y for x,y in zip(d,A))]=1
    ok=any(((t-s) in left) for d in itertools.product((-1,0,1),repeat=len(B)) for s in [sum(x*y for x,y in zip(d,B))] for t in (1,-1))
    P=[p for p in primes_upto(n) if 2*p>n]
    cond=all((L//p)%p in (1,p-1) for p in P)
    print(f"n={n:2d} exact 1/L_n attainable: {ok!s:5}  necessary cond (all p in (n/2,n] have L/p=+-1 mod p): {cond}")
