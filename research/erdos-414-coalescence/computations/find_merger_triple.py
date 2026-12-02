from itertools import combinations
from math import gcd
from fractions import Fraction

def taus(n):
    result=[0]*(n+1)
    for d in range(1,n+1):
        for k in range(d,n+1,d): result[k]+=1
    return result
t=taus(30000)
for d in range(4,129,4):
    found=[]
    D=d//4
    for a,b,c in combinations(range(1,100),3):
        if gcd(gcd(a,b),c)>1: continue
        if any(d*x%(y-x) for x,y in ((a,b),(b,c),(a,c))): continue
        (A,B),(C,E),(F,G)=[(t[d*x//(y-x)],t[d*y//(y-x)]) for x,y in [(a,b),(b,c),(a,c)]]
        det=F*E*B-A*C*G
        num=D*(A*C-F*(A+E))
        if not det: continue
        e1=Fraction(num,det)
        e2=(D+B*e1)/A
        e3=(D+E*e2)/C
        if all(e>0 and e.denominator==1 for e in (e1,e2,e3)):
            found.append((max(e1,e2,e3),c,a,b,tuple(map(int,(e1,e2,e3)))))
    if found:
        print(d, min(found), flush=True)
