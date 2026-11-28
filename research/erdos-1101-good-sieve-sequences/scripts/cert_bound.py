# Sanity check of the certificate-exclusion bound in PROOF.md (block model, phi = C constant).
# Computes the explicit upper bound for log E[X_t] from the proof's inequality chain:
#   log E X_t <= Lambda(t+1) + 1 + M log(C't) + (1-theta) sum_{r<=M} log b_{K0+r} + sum_{i>K0} b_i^theta
# with b_i = min(1, Lam' * gamma_{k(i)}), gamma_k = (T(k)+1)/2^k, T(k) = floor(2^(k/C)).
# Usage: python3 cert_bound.py C eta Cprime
import math, sys
C=float(sys.argv[1]); eta=float(sys.argv[2]); Cp=float(sys.argv[3])
theta=eta/3; k0=int(C*C)+1
def T(k): return 0 if k<k0 else int(2**(k/C))
# index -> block: build cumulative
blocks=[]  # (k, first index, last index)
k=k0; last=0
LOG2=math.log(2)
while last < 10**7:
    Tk=T(k)
    if Tk>last: blocks.append((k,last+1,Tk)); last=Tk
    k+=1
def kidx(i):
    lo,hi=0,len(blocks)-1
    while lo<hi:
        mid=(lo+hi)//2
        if blocks[mid][2]>=i: hi=mid
        else: lo=mid+1
    return blocks[lo][0]
K0=T(k0)
for t in [10**3,10**4,10**5,10**6,3*10**6]:
    M=math.ceil((1+eta)*t)
    # Lambda(t+1)
    Lam=0.0
    for (kb,a,b) in blocks:
        if a>t+1: break
        cnt=min(b,t+1)-a+1
        Lam+=cnt*(kb+1)*LOG2
    Lamp=(Lam+LOG2)/LOG2
    sb=0.0
    for r in range(1,M+1):
        kk=kidx(K0+r); lg=math.log(T(kk)+1)-kk*LOG2
        sb+=min(0.0,math.log(Lamp)+lg)
    st=0.0
    for (kb,a,b) in blocks:
        if b<=K0: continue
        lg=math.log(T(kb)+1)-kb*LOG2
        st+=(b-max(a,K0+1)+1)*math.exp(theta*min(0.0,math.log(Lamp)+lg))
    bound=Lam+1+M*math.log(Cp*t)+(1-theta)*sb+st
    print(f"t={t:>8} logEX<= {bound:14.1f}   (per t log t: {bound/(t*math.log(t)):7.3f})")
