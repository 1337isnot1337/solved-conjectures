from random import Random
from itertools import combinations
rng=Random(20261214)

def edge(a,b):return tuple(sorted((a,b)))
def can_anchor(N,owner,cap):
    use={};counts={k:0 for k in cap}
    def go(i):
        if i==len(N):return True
        for s in N[i]:
            g=owner[s]
            k=2 if g is None else 1
            if use.get(s,0)>=k or (g is not None and counts[g]>=cap[g]):continue
            use[s]=use.get(s,0)+1
            if g is not None:counts[g]+=1
            if go(i+1):return True
            use[s]-=1
            if g is not None:counts[g]-=1
        return False
    return go(0)
anchor=0
for _ in range(600):
    s=rng.randint(2,9);e=rng.randint(1,7)
    owner=[rng.choice([None,0,1,2]) for j in range(s)]
    N=[{j for j in range(s) if rng.random()<.46} for i in range(e)]
    ok=True
    for mask in range(1,1<<e):
        I=[v for v in range(e) if mask>>v&1]
        B=set().union(*(N[v] for v in I))
        z=2*sum(owner[j] is None for j in B)+sum(min(2,sum(owner[j]==g for j in B)) for g in range(3))
        if z<len(I):ok=False;break
    assert can_anchor(N,owner,{0:2,1:2,2:2})==ok
    anchor+=1

cycles=0
for _ in range(600):
    strict=rng.randint(1,4);e=rng.randint(1,10)
    p=[rng.randint(2,5) for j in range(strict+e)]
    P=[];A=[];n=0
    for j,r in enumerate(p):
        sz=r+(j<strict)
        P.append(list(range(n,n+sz)));n+=sz
    S=n
    for r in p:
        A.append(list(range(n,n+r)));n+=r
    E=set(combinations(range(S),2))
    for a,b in zip(A,P):E|={edge(x,y) for x in a for y in b}
    eq=list(range(strict,strict+e));rng.shuffle(eq)
    k=rng.randint(1,min(e,2*strict))
    cuts=[0]+sorted(rng.sample(range(1,e),k-1))+[e]
    chains=[eq[l:r] for l,r in zip(cuts,cuts[1:])]
    T=[(i,z) for i in range(strict) for z in (0,1)]
    rng.shuffle(T)
    paths=[]
    for j,r in enumerate(p[:strict]):
        W=[P[j][0]]
        for u,v in zip(A[j],P[j][1:]):W.extend([u,v])
        paths.append(W)
    prepend={}
    for chain,(i,side) in zip(chains,T):
        target=paths[i][0 if side==0 else -1];Q=[]
        for g in chain:
            for s,u in zip(P[g],A[g]):Q.extend([s,u])
        for a,b in zip(Q,Q[1:]+[target]):E.add(edge(a,b))
        prepend[i,side]=Q
    W=[]
    for i,P0 in enumerate(paths):
        W+=prepend.get((i,0),[])+P0+list(reversed(prepend.get((i,1),[])))
    assert sorted(W)==list(range(n))
    assert all(edge(a,b) in E for a,b in zip(W,W[1:]+W[:1]))
    cycles+=1
print(f"Checked {anchor} literal anchor-flow equivalences and {cycles} directed chain assemblies.")


# Two equality cycles: verify the direct-anchor / one-chain / spanning
# two-cycle dichotomy from the real neighbourhood constraints.
count=0
for _ in range(1000):
    t=rng.randint(2,4);p=[rng.randint(t,t+3),rng.randint(t,t+3)]
    strict=rng.randint(0,3);free=rng.randint(0,4)
    P=[set(range(p[0])),set(range(p[0],sum(p)))]
    S=sum(p)+3*strict+free
    owner=[-2]*sum(p)+[j for j in range(strict) for _ in range(3)]+[None]*free
    B=[P[i]|{v for v in range(S) if rng.random()<.35} for i in range(2)]
    if any(len(B[i])<p[i]+t for i in range(2)):continue
    U=B[0]|B[1]
    if (strict>0 or len(U)<S) and len(U)<sum(p)+t:continue
    R=[{v for v in B[i] if owner[v]!=-2} for i in range(2)]
    D=[bool(B[i]&P[1-i]) for i in range(2)]
    finite=(any(a!=b or owner[a] is None for a in R[0] for b in R[1])
        or any(R[i] and D[1-i] for i in range(2))
        or ((not R[0] and not R[1]) and strict==0 and free==0 and all(D)))
    assert finite,(p,B,strict,free)
    count+=1
print(f"Checked {count} valid boundary pairs for the two-equality closure dichotomy.")
