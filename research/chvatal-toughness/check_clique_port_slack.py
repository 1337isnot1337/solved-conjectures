from itertools import combinations, permutations, product
from random import Random
def inject(rows):
    match={}
    def dfs(i,seen):
        for v in rows[i]:
            if v in seen:continue
            seen.add(v)
            if v not in match or dfs(match[v],seen):
                match[v]=i
                return True
        return False
    if not all(dfs(i,set()) for i in range(len(rows))):return None
    return [next(v for v in match if match[v]==i) for i in range(len(rows))]
def cycles(p):
    U=set(range(len(p)));out=[]
    while U:
        i=min(U);C=[]
        while i in U:
            U.remove(i);C.append(i);i=p[i]
        out.append(C)
    return out
def lift(A,B,s):
    r=len(A);K=set(range(s));F=inject(A)
    assert F is not None
    F+=sorted(K-set(F))
    N=[{j for j in range(s) if F[j] in B[i]} for i in range(r)]+[K]*(s-r)
    p=inject(N);assert p is not None
    while len(C:=cycles(p))>1:
        D=[next((v for v in c if v>=r),None) for c in C]
        dummies=[v for v in D if v is not None]
        if len(dummies)>1:
            x,y=dummies[:2]
        else:
            x=next(c[0] for c,d in zip(C,D) if d is None)
            y=next(y for y in range(r,s) if p[y] in N[x])
        p[x],p[y]=p[y],p[x]
        assert len(cycles(p))==len(C)-1
    for i in range(r):
        assert F[i] in A[i] and F[p[i]] in B[i] and p[i]!=i
    return p
count=0
for r,s in ((1,2),(1,3),(2,3),(2,4),(3,4)):
    Q=[set(c) for k in range(r+1,s+1) for c in combinations(range(s),k)]
    A0=[{i} for i in range(r)]
    for B in product(Q,repeat=r):
        lift(A0,B,s)
        count+=1
rg=Random(20261214)
for _ in range(6000):
    r=rg.randint(1,12);s=rg.randint(r+1,r+10)
    K=list(range(s));P=rg.sample(K,r)
    A=[{x}|{y for y in K if rg.random()<0.4} for x in P]
    B=[set(rg.sample(K,rg.randint(r+1,s))) for i in range(r)]
    lift(A,B,s)
    count+=1
# Independently enumerate small Hamilton cycles for the sharpness witnesses.
def ham(N,E):
    for P in permutations(range(1,N)):
        P=(0,)+P+(0,)
        if all(tuple(sorted(z)) in E for z in zip(P,P[1:])):return True
    return False
bad=0
for r in range(1,4):
    for q in range(1,4):
        s=r+q
        if r+s>8:continue
        E=set(combinations(range(s),2))|{(j,s+i) for j in range(r) for i in range(r)}
        assert not ham(r+s,E)
        bad+=1
print(f"Checked {count} cycle-cover lifts with colliding ports and {bad} sharpness witnesses.")


# Exact degree-r theorem: independently enumerate all layouts of the paths,
# allowing both orientations, all separator orders and every gap composition.
def layouts(r,s):
    for mid in permutations(range(1,r)):
        O=(0,)+mid
        for layout in product((0,1),repeat=r):
            ports=[(2*i+layout[i],2*i+1-layout[i]) for i in O]
            for seq in permutations(range(s)):
                for breaks in combinations(range(1,s),r-1):
                    stops=(0,)+breaks+(s,)
                    yield tuple((ports[i][1],seq[stops[i]]) for i in range(r))+tuple(
                        (ports[(i+1)%r][0],seq[stops[i+1]-1]) for i in range(r))

exact=sharp=0
for r,s in ((1,2),(1,3),(2,3),(2,4),(3,4),(3,5)):
    Q=[set(c) for k in range(r,s+1) for c in combinations(range(s),k)]
    L=tuple(layouts(r,s))
    # All incoming/outgoing sets for r<=2; sample broad patterns for r=3.
    tests=product(Q,repeat=2*r) if r<=2 else (
        tuple(rg.choice(Q) for _ in range(2*r)) for _ in range(1000))
    for A in tests:
        expected=not (len(A[0])==r and all(a==A[0] for a in A))
        assert any(all(v in A[i] for i,v in W) for W in L)==expected,(r,s,A)
        exact+=1
        sharp+=not expected
    for a in combinations(range(s),r):
        A=[set(a)]*(2*r)
        assert not any(all(v in A[i] for i,v in W) for W in L)
        sharp+=1
print(f"Checked {exact} exact reversible-port layouts and {sharp} rigid-neighborhood exclusions.")
