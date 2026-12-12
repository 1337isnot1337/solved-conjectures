from math import gcd
from itertools import permutations
from collections import Counter

def field(m, poly):
    size = 2**(2*m)-1
    exp = []
    lg = {}
    u=1
    for i in range(size):
        assert u and u not in lg
        exp.append(u)
        lg[u]=i
        u <<= 1
        if u > size:
            u ^= poly
    assert u==1
    def mul(x,y):
        return exp[(lg[x]+lg[y])%size] if x and y else 0
    def inv(x): return exp[-lg[x]]
    return exp, mul, inv

def run(m,poly):
    q=2**m
    n=q+1
    E,mul,inv=field(m,poly)
    U=E[::q-1]
    assert len(U)==n
    def pw(x,a):
        y=1
        for _ in range(a): y=mul(x,y)
        return y
    # z in the affine F_q chart including zero, tau primitive
    chart={}
    for x in [0]+E[::n]:
        u=mul(x^E[1],inv(x^E[q]))
        assert u in U and u!=1
        chart[u]=x
    assert len(chart)==q
    for a,b in ((1,4),(1,5),(2,3),(3,4),(2,7),(3,10),(4,9),(5,8),(3,16)):
        if gcd(n,a*b*(a-b)*(a+b))!=1:continue
        rows=[[1,pw(u,a),pw(u,b),pw(u,a+b)] for u in U]
        Z=[(inv(1^x),inv(1^y)) for _,x,y,_ in rows[1:]]
        val=0
        combos=Counter()
        for i,(x,y) in enumerate(Z,1):
            groups={}
            for j,(w,v) in enumerate(Z,1):
                if i==j:continue
                slope=mul(y^v,inv(x^w))
                groups.setdefault(slope,[]).append(j)
            for ys in groups.values():
                d=len(ys)
                val+=d*(d-1)
                combos[d+2]+=d
                if m==4:
                    # Laplace expansion after removing [1,1,1,1]
                    def det(i,j,k):
                        x,y,z=[tuple(1^u for u in rows[v][1:]) for v in [i,j,k]]
                        return (mul(x[0],mul(y[1],z[2])^mul(y[2],z[1])) ^
                          mul(x[1],mul(y[0],z[2])^mul(y[2],z[0])) ^
                          mul(x[2],mul(y[1],z[0])^mul(y[0],z[1])))
                    j=ys[0]
                    assert set(ys)=={k for k in range(1,n) if k!=i and not det(i,j,k)}
        assert sum(combos.values())==q*(q-1) and max(combos)<=a+b
        if a==1 and b==4:
            assert val==q*(q-1)*2
        print("quadruples",m,a,b,val,sorted(combos),flush=True)
for m,poly in [(4,0x11d),(6,0x1053),(8,0x1100b)]: run(m,poly)
for m in range(4,17,2):
    q=2**m;n=q+1
    checks=0
    for r in range(2,q,2):
        L=r&-r
        count=0
        for a in range(1,L,2):
            v=-a*r*pow(L,-1,n)%n
            count+=sum(1 for b in (v,v-n) if b%2 and abs(b)<q//L)
        assert count==sum(1 for a in range(1,L,2) if a*r<q)
        assert count>0
        assert count%2 or (r%4==0 and 3*r<q)
        checks+=1
    print("mask tests",m,checks)
