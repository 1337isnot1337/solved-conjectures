"""Exact integer checks of every displayed inequality in the all-k proof of #3543, and a test of the
theorem itself on all self-dual monotone families on six points. Usage: ld-verify.py KMAX"""
import sys
from math import comb
from fractions import Fraction as Q
def C(a,b): return comb(a,b) if 0<=b<=a else 0
def le(a,b,name,n,k):
    assert a<=b,(name,n,k,a,b)
def ineq(n,k):
    W=[C(n-5,k-j) for j in range(7)]
    D4=C(n-2,k-2)+C(n-5,k-4)
    assert D4==W[2]+3*W[3]+4*W[4]+W[5]
    le(3*W[3],W[2],'t',n,k); le(3*W[4],W[3],'t',n,k); le(3*W[5],W[4],'t',n,k)
    E=C(n-6,k-3)
    le(W[5],C(n-8,k-4),'4.1',n,k)
    le(81*W[4]**2,4*W[2]*E,'pair',n,k); le(243*W[4]*W[5],4*W[2]*E,'pt',n,k); le(729*W[5]**2,4*W[2]*E,'empty',n,k)
    le(4*C(n-6,k-4),W[3],'comp',n,k); le(7*E,2*W[2],'2/7',n,k)
    S=W[2]+4*W[3]+6*W[4]+4*W[5]+W[6]  # not used for m=5
    if k<5: return
    W=[C(n-6,k-j) for j in range(8)]
    D=C(n-2,k-2); assert D==W[2]+4*W[3]+6*W[4]+4*W[5]+W[6]
    le((3*k-7)*W[3],(k-2)*W[2],'r3',n,k); le(3*(3*k-7)*W[4],(k-3)*W[2],'r4',n,k)
    for j in (3,4,5): le(3*W[j+1],W[j],'r',n,k)
    E=C(n-8,k-4); E1=C(n-7,k-3)
    le(9*W[4],16*E,'W4/E',n,k); le(9*W[4],4*E1,'W4/E1',n,k); le(27*W[5],16*E,'W5/E',n,k)
    le(W[1]*(k-2)*(k-3)*4,W[2]*(n-6)*(n-7),'one point',n,k)
    le(6*W[3]+24*W[4]+6*W[5]+5*W[6]+Q(W[2],4),6*W[2],'5.1',n,k)
    c=2+Q(32,81)+Q(32,27)+Q(64,9)
    le(2*W[3]+8*W[4]+c*W[5],2*W[2],'5.2',n,k)
    le(16*(W[4]-C(n-8,k-4)),7*W[4],'7/16',n,k)
    c=1+Q(16,81)+Q(64,27)+Q(32,3)
    le(E1+Q(7,4)*W[4]+c*W[5],W[2],'5.3',n,k)
    le(Q(61,5)*W[5],C(n-7,k-2),"g'",n,k)
    le(W[4]+W[5]+5*Q(27,22)*W[5],W[2],'size',n,k)
    def R(c): return Q(C(n-2-c,k-2),C(n-2-c,k-c))
    for c in range(2,min(k,12)+1): assert R(c)>=3**(c-2),('R',n,k,c)
    le(C(n-5,k-4),C(n-7,k-2),'t=4',n,k)
    for t in range(4,min(k,12)+1): le(2*C(n-1-t,k-t),C(n-2-t,k-2),'t',n,k)
for k in range(5,3000):
    assert Q(k-2,4*k-10)+Q(7,12)*Q(k-3,3*k-7)==Q(4,9)+Q(7-k,36*(2*k-5)*(3*k-7))<=Q(446,1000)
    assert Q(14*k-36,3*k-7)<Q(14,3)
assert Q(14,3)+Q(6,27)+Q(5,81)+Q(1,4)<6 and 2+Q(32,81)+Q(32,27)+Q(64,9)<=Q(107,10) and Q(107,270)<=Q(4,10) and Q(14,9)+Q(4,10)<2
assert 1+Q(16,81)+Q(64,27)+Q(32,3)<=Q(143,10) and Q(143,270)<Q(53,100) and Q(446,1000)+Q(53,100)<1
assert 6+Q(40,9)+Q(40,27)+Q(20,81)+Q(4,243)<Q(122,10) and Q(122,270)<Q(46,100) and Q(1,9)+Q(1,27)+Q(135,22*27)<Q(4,10)
assert Q(1,9)+Q(1,3)+6*Q(4,81)+4*Q(4,243)+Q(4,729)==Q(592,729) and Q(4,243)+Q(2,7)+Q(4,27)+Q(1,4)<1 and Q(3,2)+Q(32,243)<2
print('constants ok')
K=int(sys.argv[1]); cnt=0
for k in range(4,K+1):
    for n in list(range(4*k-4,4*k+30))+[5*k+j for j in range(3)]+[6*k,7*k,9*k,13*k,30*k,100*k,2*k**3,k**4]:
        if n>=4*k-4: ineq(n,k); cnt+=1
print('inequalities ok:',cnt,'pairs (n,k), k <=',K)
# all maximal intersecting families on 6 points = self-dual monotone functions, by choosing one of each complementary pair
m=6; full=(1<<m)-1; order=sorted(range(1<<m),key=lambda s:(bin(s).count('1'),s)); small=[s for s in order if bin(s).count('1')<3 or (bin(s).count('1')==3 and s&1)]
fams=[]
def rec(i,chosen):
    if i==len(small): fams.append(frozenset(chosen)); return
    s=small[i]
    for a in (s,full^s):
        if all(a&b for b in chosen if b!=a) and a: rec(i+1,chosen+[a])
rec(0,[])
print('maximal intersecting families on 6 points:',len(fams))
prof=set()
for F in fams:
    v=[[0]*(m+1) for _ in range(m)]
    for s in F:
        for i in range(m):
            if s>>i&1: v[i][bin(s).count('1')]+=1
    prof.add(tuple(sorted(tuple(r) for r in v)))
print('degree profiles:',len(prof)); bad=0; tight=set()
for k in range(4,31):
    for n in list(range(4*k-6,4*k+12))+[5*k,6*k,8*k,12*k]:
        w=[C(n-6,k-j) for j in range(7)]
        for pr in prof:
            d=sorted((sum(a*b for a,b in zip(r,w)) for r in pr),reverse=True)
            rest=0
            for l in (4,5):
                if l<=k:
                    B=C(n-2,k-2)+C(n-l-1,k-l)
                    if d[l]>B:
                        if n>=4*k-4: bad+=1
                        else: tight.add((l,n-4*k))
print('violations for n>=4k-4:',bad,'; violations below occur at (l,n-4k):',sorted(tight))
