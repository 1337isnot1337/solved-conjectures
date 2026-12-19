# First mod-4 obstruction beyond the stabilized parity sieve

Partial checkpoint for Erdős #324, issue #1202. At width ratio $`81/41`$, the good-prime parity tests previously stabilized at four patterns for quotient curves 1 and 2. I lifted these patterns from the groups modulo twice the group to the groups modulo four times the group, and the prime 37 eliminates **two of the four entire parity patterns**. The other two remain; no curve or conjecture is resolved by this computation.

Use the [certified quotient bases and tangent comparison](dot1-pure-quintic-tangent-square-classes.md), with the exact generating points copied below. Each quotient has rank 4, with four infinite-order points and the point $`(0,0)`$ of order two generating modulo doubling. If $`G`$ is an abelian group, any subset that generates $`G/2G`$ also generates $`G/4G`$: subtract an initial choice, write the remainder as $`2u`$, and represent $`u`$ modulo $`2G`$. Thus for each old mask it suffices to add twice each subset of the four infinite-order points on each quotient. The torsion generator contributes nothing when doubled. No assertion about odd saturation or a full integral Mordell–Weil basis is needed.

For each good prime the checker enumerates the points of each quotient, identifies the exact cosets of $`4E_i(\mathbb F_p)`$, and evaluates both quotient maps on each point of the **same** reduced plane quartic. If a pair of cosets does not occur, the rational lifts in that pair cannot come from a point of the quartic. The code checks nonsingularity and includes points at infinity; a rational input in an integral good model whose x-coordinate denominator is divisible by $`p`$ reduces to the identity.

* Initially: four parity masks $`273,370,413,510`$, each with 256 lifts (1,024 total).
* At 37: all lifts of $`370,413`$ are excluded; masks $`273,510`$ keep 512 lifts in total.
* Through 3,001: none of the other 423 good primes checked remove another lift.
* At 5: the [earlier nodal calculation](dot1-pure-quintic-exact-local-five.md) also has a mod-4 version, since the smooth torus has order four and the formal subgroup is uniquely 4-divisible. If $`Z\equiv0\bmod5`$, both torus coordinates are 1; otherwise both are nonsquares. This removes no additional standing lifts.

Third quotient status: at $`81/41`$, PARI 2-descent and the dual 2-isogenous curve certify rank three. Searches on both models through effort nine yielded only two independent points combined, so the third quotient is not used for exclusion here.

## Reproduction

Save the following fixture as `basis8141.txt`. Coordinates are in the integral models scaled by $`s=5\cdot41^5`$; each row gives the numerator and denominator of $`x`$, the numerator and denominator of $`y`$, and the torsion order (zero denotes infinite order). The source of the initial masks is the preceding tangent comparison. Then run the Python checker below from the same directory.

```text
[273, 370, 413, 510]
[20198279720296030050, 2476037802061096990100048053347589850625, 5]
[1648544174217902835764100, 1369, 2136128124244806945266084281376475750, 50653, 0]
[18317157491310031508490000, 564001, 156188614936816944246219881338519582500, 423564751, 0]
[2839205204046783158894721225, 229916569, 657220109312122646324699268298710222306750, 3486224935747, 0]
[106608862444968707355582343209, 4337144449, 84692092473110027193714160487176900368970602, 285631321977793, 0]
[0, 1, 0, 1, 2]
[20198279720296030050, 23109671456333033112890191297281650625, 5]
[1543544128399055625, 1, 9352609910190796196926676250, 1, 0]
[143836078890150225, 529, 964579603494110786855347641750, 12167, 0]
[4864564474728578127225, 49, 372566141752791563461010965934250, 343, 0]
[192477166564559383361025, 58081, 256120454973664221050542897230027750, 13997521, 0]
[0, 1, 0, 1, 2]
```

```python
from ast import literal_eval
from fractions import Fraction
from math import isqrt
from pathlib import Path
m,n=81,41
q=Fraction(m,n)**5
s=5*n**5
it=iter(map(literal_eval,Path("basis8141.txt").read_text().splitlines()))
K=next(it)
J=[]
for _ in range(2):
    a,b,d=next(it)
    J.append((a,b,[next(it) for _ in range(d)]))
assert tuple(len(j[2]) for j in J)==(5,5)
rankmask=0b1111
M=16
live=[]
for k in K:
    lo,hi=k%32,k//32
    for a in range(M):
        for b in range(M):
            live.append((lo,hi,a,b))
def perms(A,B,G,p):
    a,b=A%p,B%p
    if b*(a*a-4*b)%p==0: return None
    O=None
    def add(P,Q):
        if P is None:return Q
        if Q is None:return P
        x,y=P; u,v=Q
        if x==u:
            if (y+v)%p==0:return None
            l=(3*x*x+2*a*x+b)*pow(2*y,-1,p)%p
        else:l=(v-y)*pow(u-x,-1,p)%p
        w=(l*l-a-x-u)%p
        return w,(l*(x-w)-y)%p
    S={}
    for z in range(p): S.setdefault(z*z%p,[]).append(z)
    pts=[None]+[(x,y) for x in range(p) for y in S.get(x*(x*x+a*x+b)%p,[])]
    gd=[None if xd%p==0 else (xn*pow(xd,-1,p)%p,yn*pow(yd,-1,p)%p) for xn,xd,yn,yd,_ in G]
    assert set(gd)<=set(pts)
    def double(P):return add(P,P)
    D={double(double(P)) for P in pts}
    labels={}; num=0
    for P in pts:
        if P not in labels:
            for Q in D: labels[add(P,Q)]=num
            num+=1
    assert len(labels)==len(pts)
    def basis(g):
        W=[None]
        for P in g:W.extend(add(Q,P) for Q in W[:])
        return W
    W=basis(gd); V=basis([double(P) for P in gd[:4]])
    reps={(k,l):labels[add(W[k],V[l])] for k in range(32) for l in range(16)}
    return labels,reps
def mapped(g,H,p):
    labels=[t[0] for t in H]
    Q=q.numerator*pow(q.denominator,-1,p)%p
    sc=s%p
    def F(t,z):return (5*t**4+10*t*t*z*z+z**4)%p
    tab={}
    for y in range(p):tab.setdefault(F(y,1),[]).append(y)
    out=set()
    if pow(Q,(p-1)//4,p)==1 if p%4==1 else pow(Q,(p-1)//2,p)==1:
        out.add((labels[0][None],labels[1][None]))
    for x in range(p):
        for y in tab.get(Q*F(x,1)%p,[]):
            P=(sc**2*Q*y*y%p,sc**3*Q**2*y*(x*x+1)%p)
            R=(sc**2*Q*x*x%p,sc**3*Q*x*(y*y+1)%p)
            out.add((labels[0][P],labels[1][R]))
    return out
num=0
for p in range(7,3002,2):
    if any(p%d==0 for d in range(2,isqrt(p)+1)) or m*n%p==0:continue
    if ((q-1)*(q+4)*(4*q+1)).numerator%p==0:continue
    H=[perms(*j,p) for j in J]
    if not all(H):continue
    num+=1
    W=mapped(J,H,p)
    keep=[(k,l,a,b) for k,l,a,b in live if (H[0][1][k,a],H[1][1][l,b]) in W]
    if len(keep)!=len(live):print(p,len(keep),flush=True)
    live=keep
    if not live:break
print("FINAL",num,len(live),sorted({k+32*l for k,l,a,b in live}),flush=True)
def log5(G):
    L=[]
    for xn,xd,yn,yd,_ in G:
        x=Fraction(xn,xd*s*s); y=Fraction(yn,yd*s**3)
        if x.denominator%5==0:
            L.append(0)
            continue
        X=x.numerator*pow(x.denominator,-1,5)%5
        Y=y.numerator*pow(y.denominator,-1,5)%5
        assert X!=4
        t=Y*pow(X+1,-1,5)%5
        u=(t-2)*pow(t+2,-1,5)%5
        L.append([1,2,4,3].index(u))
    return L
ls=[log5(j[2]) for j in J]
def torus(u,v,L):
    return sum(((u>>i&1)+2*(v>>i&1))*L[i] for i in range(5))%4
def at5(k,l,a,b):
    u,v=torus(k,a,ls[0]),torus(l,b,ls[1])
    return (u==v==0) or (u%2==v%2==1)
live=[w for w in live if at5(*w)]
print("AFTER5",len(live),sorted({k+32*l for k,l,a,b in live}))
```
