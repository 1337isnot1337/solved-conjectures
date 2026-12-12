from math import ceil,isqrt
from collections import Counter
S=506/225
logs=Counter()
out=[]
for d in range(3,1500):
 # nκ ≤ d^3 + A d(d-1) + (κ - 2d +1)d + κ
 for k in range((d+1)//2,d):
    Amin0=((S*d*d-1)*k-d**3-(k-2*d+1)*d)/(d*(d-1))
    if 2*Amin0>k:break
    assert k/d<.572 and Amin0>.12*d
    # nκ=(d+τ) (d^2 -u d+p)
    T=(d-k)**2/k
    assert T>k/2
    Amin=max(Amin0,S*d*k/(d+T)-d+T)
    # p <=(k-A d)/τ which is negative.
    if 2*Amin>k:continue
    logs["d,k"]+=1
    for A in range(ceil(Amin-1e-8),k//2+1):
        logs["d,k,A"]+=1
        # min edge triangle
        L=(k-2*A+2)//4
        M=L+(d-1-L)//(A-1)
        # for min edge: -B>= tau(tau-A)+(A d-k)/tau
        lower=T*(T-A)+(A*d-k)/d
        upper=3*d-2+(M-2+A)*L-k
        if lower>upper:continue
        if lower>(d**3+A*d*(d-1) + k - S*d*d*k)/d:continue
        out.append((d,k,A,L,M,round(T,2),round(lower,1),upper))
print(logs,len(out))
print(out[:15])
print(out[-10:])

