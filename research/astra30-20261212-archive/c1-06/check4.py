import sympy as sp
from itertools import combinations
from check import truncated_witt,graph,bits,pairs
d,D,x,z=sp.symbols('d D x z')
U=sp.Rational(337,150);k=x*d; a=k/2-D
R=z*(z-x/2);f=1+x/2-U*x-R
low=d*d*R+z*d*D+a-x
rhs=d**3+a*d*(d-1)-d*low+k-U*d*d*k
assert not sp.expand(rhs-d**2*(d*f-(1+z-2/d)*D-x*(1-2/d)))
high=(3-x)*d-2+(d-3+a)*D
assert not sp.expand(high-low-d*(3-3*x/2-(2-x)/d+(1+x/2-z)*D-D*(2+D)/d-d*R))
Q=sp.cancel((x**2*(R-5*f)).subs(z,(1-x)**2/x))
assert sp.expand(Q)==3*x**4-sp.Rational(139,15)*x**3+28*x**2-24*x+6
p=sp.Rational(27,50)
q,q1=[j.subs(x,p) for j in [Q,Q.diff(x)]]
assert (q,q1)==(sp.Rational(4533,6250000),sp.Rational(1443,62500))
assert sp.discriminant(Q.diff(x,2)-30,x)<0 and q1**2<60*q
assert all(sp.Rational(a,40)<=sp.Rational(a-2,2*a) for a in range(3,14))
print("Two walk substitutions, quartic, tangent and small degrees exact")
def verify(G,roots,valid=True):
    separated=0
    n=len(G);d=G[0].bit_count();T,r,s=roots
    a=T-r-s;b=r*s-T*(r+s);c=T*r*s
    k,res=divmod((d+T)*(d-r)*(d-s),n)
    assert res==0
    nbs=[list(bits(r)) for r in G]
    for x in range(n):
        counts=[(G[x]&G[y]).bit_count() for y in range(n)]
        F=[y for y in range(n) if not counts[y] and not (G[x]>>y&1)]
        for y in range(n):
            assert sum(counts[u] for u in nbs[y]) + a*counts[y]+b*(G[x]>>y&1)+c*(x==y)==k
        S={y:sum(1<<u for u in nbs[x] if not (G[u]>>y&1 or G[u]&G[y])) for y in F}
        for y in F:
            assert S[y].bit_count()>=d-k
            assert sum(z in S for z in nbs[y])>=d-k
            separated+=sum(bool(S[y]&S[z]) for z in nbs[y] if z in S)
    assert valid==(separated==0)
    print("Walk identity and last layer",n,d,k,separated)
verify(graph(12,((i,j) for i,j in combinations(range(12),2) if (i//2-j//2)%6 in (0,1,5))),(3,3,-1),False)
verify(graph(6,((i,j) for i,j in combinations(range(6),2) if i//3==j//3 or j-i==3)),(2,1,0))
S=list(map(set,combinations(range(7),3)))
verify(graph(35,((i,j) for i,j in combinations(range(35),2) if not S[i]&S[j])),(3,2,-1))
verify(truncated_witt(),(8,4,-3))

