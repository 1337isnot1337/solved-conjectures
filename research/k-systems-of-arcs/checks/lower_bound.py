# lower bound family: x in N^r, sum x <= D=k+1 -> s in Z^r (sign switches), pairwise M(s-s') = sum|t| - signchanges(t) <= D, distinct, count C(D+r,r)
import itertools, math, sys
def fam(r,D):
    out=[]
    def rec(i,left,cur,st):
        if i==r: out.append(tuple(cur)); return
        for x in range(left+1):
            if x==0: rec(i+1,left,cur+[0],st)
            elif x%2==0: rec(i+1,left-x,cur+[st*(x//2)],st)
            else: rec(i+1,left-x,cur+[-st*((x+1)//2)],-st)
    # start state: '-' for D even, '+' for D odd  (last sign)
    rec(0,D,[],-1 if D%2==0 else 1); return out
def M(t):
    nz=[a for a in t if a]; return sum(map(abs,nz))-sum(1 for a,b in zip(nz,nz[1:]) if a*b<0)
for r in range(1,5):
    for D in range(1,8 if r<4 else 6):
        F=fam(r,D); assert len(set(F))==len(F)==math.comb(D+r,r)
        mx=max(M(tuple(a-b for a,b in zip(s,u))) for s,u in itertools.combinations(F,2))
        assert mx==D,(r,D,mx)
print("lower-bound families ok")
