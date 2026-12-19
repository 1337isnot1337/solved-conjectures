"""Exhaust binary supports and balanced signings at affine order 4."""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations,product
with redirect_stdout(StringIO()):
    from verify_full_order_code import add,mul
n=4
P=list(product(range(n),repeat=2))
L=[[i*n+add(y,mul(i,x,2,n),2,n) for i in range(n)]+[n*n+x] for x,y in P]
masks=[sum(1<<i for i,ll in enumerate(L) if l in ll) for l in range(n*(n+1))]
B=[]
for d in range(n+1):
    roots=list(range(d*n,(d+1)*n))
    each=[]
    for k in (0,2,4):
        for U in combinations(roots,k):
            b=0
            for i in U:b^=masks[i]
            signs=[tuple((i,(1 if i in S else -1)) for i in U) for S in combinations(U,k//2)]
            each.append((b,k,signs))
    B.append(each)

supports=Counter(); words=Counter(); equality=Counter(); dual_switches=0
for c in product(*B):
    parity=0
    for b,k,s in c:parity^=b
    if parity:continue
    F=sum(k for _,k,_ in c)
    if not F:continue
    r=sum(k!=0 for _,k,_ in c)
    supports[F,r]+=1
    for ss in product(*(s for _,_,s in c)):
        f=dict(entry for s in ss for entry in s)
        Rtf=[sum(f.get(l,0) for l in ll) for ll in L]
        cover=[sum(l in f for l in ll) for ll in L]
        for d in (2,4):
            if any(v%d for v in Rtf):continue
            assert r>=d and F*d*(r-1)>=2*n*r*(d-1)
            assert F>=2*(n-n//d+1)
            words[d,F,r]+=1
            if F*d*(r-1)==2*n*r*(d-1):
                equality[d,F,r]+=1
                assert all(abs(v) in (0,d) for v in Rtf)
                if d==2 and F==6:
                    assert max(cover)==2 and F==6 and r==3
                    z=[v//2 for v in Rtf]
                    assert cover.count(0)==4
                    for O,c in enumerate(cover):
                        if c:continue
                        # New dual points are old projective lines outside
                        # the pencil at O. Old-infinity weights are all zero.
                        infinity=set(L[O])
                        assert all(sum(z[j] for j,ll in enumerate(L) if ell in ll)==0 for ell in infinity)
                        assert all(sum(z[j] for j,ll in enumerate(L) if ell in ll)==2*f.get(ell,0)
                                   for ell in range(n*(n+1)) if ell not in infinity)
                        assert sum(z)==0 and sum(v*v for v in z)==6
                        dual_switches+=1
assert equality=={(2,6,3):960,(2,8,2):360,(4,8,4):240}
print('Unsigned nonzero binary zero-output supports:',sum(supports.values()))
print('Balanced ternary signings by modulus:',{d:sum(v for (k,*_),v in words.items() if k==d) for d in (2,4)})
print('Pair-bound equality counts (modulus, support, active directions):',dict(equality))
assert dual_switches==3840
print("Exact dual affine switches on uncovered points:",dual_switches)
