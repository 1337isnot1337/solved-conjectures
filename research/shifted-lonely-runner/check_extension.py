#!/usr/bin/env python3
"""Verify local covers by exact intervals and count all finite exceptions.

Seed data from D. Poliakova, https://arxiv.org/abs/2609.23952 and C. Fang,
https://hexagonmath.org/pdf/2611.01188v1 (Section 2 and Appendix A).
The configurations are reconstructed from numerical data, independently of
their authors' implementations. No packages, downloads or prior output needed.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import gcd

# (constant times four, delta coefficient times four) -> speeds
A = {(2,2):(12,24,48,96), (0,-4):(16,64), (1,0):(3,9)}
B = {(2,2):(12,24,48,60,96,108,120), (0,-4):(16,64,80), (0,-8):(216,),
     (1,1):(3,9,27), (3,1):(15,45,135)}
C = {(2,2):(12,24,48,96,192), (2,-2):(60,108,120,216),
     (0,-4):(8,128), (0,4):(80,144), (0,-6):(32,),
     (1,-1):(3,45,81), (1,1):(5,9), (1,0):(15,27)}
# rule, scale, sign, half-turn. Only the menu for gain seven is used at 1080.
BASE = {
  96: ([(A,1,1,0)], {8,32,192}, {}),
  120: ([(B,1,1,0)], {8,32,36,40,72,180,192,240}, {}),
  216: ([(C,1,1,0)], {4,16,20,36,40,64,72,240,384,432}, {}),
  480: ([(A,1,1,0),(C,1,1,1),(A,5,-1,0)],
        {4,16,20,36,40,64,72,160,384,432,960},
        {3:(3,-1),9:(3,1),45:(3,-1)}),
  600: ([(A,1,1,0),(C,1,1,1),(B,5,-1,0)],
        {4,16,20,36,40,64,72,160,180,200,360,384,432,900,960,1200},
        {3:(3,-1),9:(3,1),15:(3,-1)}),
  1080: ([(C,1,1,0),(A,3,1,0),(B,5,-1,1),(B,9,-1,1),(C,5,-1,0)],
        {4,16,20,36,64,72,80,100,180,200,288,320,324,360,384,648,900,
         1200,1620,1728,1920,2160},
        {9:(1,0),15:(3,1),27:(1,-1),45:(3,-1),48:(2,2),75:(3,-1),
         135:(3,-1),144:(0,4),192:(2,2),225:(3,-1),300:(2,-2),400:(0,4),
         405:(3,-1),540:(2,-2),600:(2,-2),720:(0,4),1080:(2,-2)})
}
H = (96,120,216,480,600,768,864,1080)
J = (2400,3072,3456,3840,4320)
U0 = (96,384,864,1536,3456)


def recipe(size):
    copies,rem,ties=BASE[size]
    labels=defaultdict(set)
    for rule,c,s,b in copies:
        for (a,h),speeds in rule.items():
            for v in speeds:
                if v*c not in rem:
                    labels[v*c].add(((s*a+2*b*v*c)%4,s*h))
    assert {v for v in labels if len(labels[v])>1}==set(ties)
    assert all(x in labels[v] for v,x in ties.items())
    return rem.copy(), {v:(ties[v] if v in ties else next(iter(S))) for v,S in labels.items()}


def extend(pair,q):
    rem,P=pair
    u=2*q//3
    assert q%12==0 and q in rem
    assert not ({u,2*u,2*q,4*q} & (rem|P.keys()))
    rem.remove(q)
    rem.update((u,4*q))
    P[q]=P[2*q]=(2,2)
    P[2*u]=(0,-4)


def smooth(n):
    for p in (2,3,5):
        while n%p==0:
            n//=p
    return n==1


def covers(q,k,P):
    intervals=[]
    for v,(a,h) in P.items():
        if (4*v*k+a*q)%(4*q)==0:
            intervals.append((F((-4-h)*q,4*v),F((4-h)*q,4*v)))
    edge=-1
    for lo,hi in sorted(intervals):
        if lo>edge: break
        edge=max(edge,hi)
        if edge>=1:return True
    return False


def certify(pair,threshold,gain):
    rem,P=pair
    assert rem.isdisjoint(P)
    assert all(v>0 and smooth(v) for v in rem|P.keys())
    assert all(v%2==0 for v in rem)
    assert len(rem)-sum(v%2 for v in P)==gain
    even=rem|{v for v in P if not v%2}
    assert max(even)<=2*threshold
    cases=0
    for q in sorted(even):
        assert q%4==0
        # Primitive k are odd and coprime to q. A witness requires q | 4v.
        # Then the remaining congruence depends only on k mod 4.
        for k in (1,q-1):
            assert covers(q,k,P),(threshold,q,k)
            cases+=1
    print("size",threshold,"gain",gain,"primitive residue checks",cases)


def count(m,x):
    return sum((x+m-a)//m for a in range(1,m) if gcd(a,m)==1)


def reciprocal(ts):
    return sum(F(1,t) for t in ts)


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    # Negative control. A removed essential witness fails the stated test.
    bad=recipe(96)
    del bad[1][96]
    assert not covers(192,1,bad[1])
    for i,x in enumerate(H[:5],1):
        certify(recipe(x),x,i)
    p=recipe(600)
    for i,q in enumerate((384,432),6):
        extend(p,q)
        certify(p,H[i-1],i)
    p=recipe(1080)
    certify(p,1080,7)
    for i,q in enumerate((384,1200,1536,1728,1920,2160),8):
        extend(p,q)
        certify(p,(H+J)[i-1],i)
    p=recipe(96)
    for j in range(3):
        extend(p,192*4**j)
        certify(p,96*4**(j+1),2+j)
    assert tuple(sorted(96*9**i*4**j for i in range(3) for j in range(4)
                        if 96*9**i*4**j<=5400))==U0
    slope=F(4,15)*reciprocal(H)+F(1,3)*reciprocal(J)
    assert slope==F(89633,10368000)
    for m,d,b in ((30,F(4,15),F(14,15)),(6,F(1,3),F(2,3))):
        assert count(m,m)==m*d
        assert all(count(m,k)>=d*(k+1)-b for k in range(m))
    penalty=F(14,15)*len(H)+F(2,3)*len(J)
    assert penalty==F(54,5) and (120*slope-1)*262>penalty-1>0
    slack=[]
    for h in range(1,262):
        g=sum(count(30,120*h//t) for t in H)+sum(count(6,120*h//t) for t in J)
        slack.append(g-h)
        assert g>=h,(h,g)
    total=slope+(F(1,96)*F(9,8)*F(4,3)-reciprocal(U0))/3
    assert total==F(30461,3456000) and total/(1-total)==F(30461,3425539)
    print("finite counts",len(slack),"tight",[i for i,s in enumerate(slack,1) if s==0])
    print("liminf",total/(1-total),"floor n/119")


if __name__=="__main__":
    main()
