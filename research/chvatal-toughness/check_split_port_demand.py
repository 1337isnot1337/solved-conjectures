from itertools import combinations
from random import Random

def edge(a,b):return tuple(sorted((a,b)))
def ham(n,E):
    A=[0]*n
    for u,v in E:A[u]|=1<<v;A[v]|=1<<u
    L={(1,0)}
    for i in range(n-1):
        L={(m|1<<w,w) for m,v in L for w in range(n)
           if not (m>>w)&1 and (A[v]>>w)&1}
    return any(A[v]&1 for m,v in L)
rng=Random(20261214)
cases=observed=flowcases=0
for _ in range(450):
    s=rng.randint(2,4);q=rng.randint(2,3)
    S=set(range(s));M=s;N=s
    A=set(combinations(range(s),2));B=set(A)
    for i in range(q):
        r=rng.randint(1,3)
        ports={x for x in S if rng.random()<.6}
        # Here each shore is an explicit union of p_i cliques,
        # so the path-cover number is p_i exactly.
        p=rng.randint(1,r)
        cuts=sorted(rng.sample(range(1,r),p-1))
        clusters=[list(range(M+a,M+b)) for a,b in zip([0]+cuts,cuts+[r])]
        for D in clusters:A|=set(combinations(D,2))
        A|={(x,y) for x in ports for y in range(M,M+r)}
        B|={(x,y) for x in ports for y in range(N,N+p)}
        M+=r;N+=p
    aa=ham(M,A);bb=ham(N,B)
    assert aa==bb
    if aa:observed+=1
    cases+=1

def slots(S,sets):
    # Literal independent clone-to-port pair assignment
    choices=[list(combinations(sorted(B),2)) for B in sets]
    choices.sort(key=len)
    count=[0]*S
    def go(i):
        if i==len(choices):return True
        for a,b in choices[i]:
            if count[a]<2 and count[b]<2:
                count[a]+=1;count[b]+=1
                if go(i+1):return True
                count[a]-=1;count[b]-=1
        return False
    return go(0)
for _ in range(1000):
    s=rng.randint(3,9);q=rng.randint(2,3)
    p=[rng.randint(1,4) for i in range(q)]
    d=[max(v,2) for v in p]
    B=[{j for j in range(s) if rng.random()<.65} for i in range(q)]
    good=True
    for mask in range(1,1<<q):
        I=[i for i in range(q) if (mask>>i)&1]
        X=set().union(*(B[i] for i in I))
        if len(X)<sum(d[i] for i in I)+(2 if len(X)<s else 0):
            good=False;break
    if good:
        assert slots(s,[B[i] for i in range(q) for _ in range(p[i])])
        flowcases+=1
s=7;R={6};A=set(combinations(range(s),2))
F=[{2*i,2*i+1}|R for i in range(3) for j in range(2)]
A|={(x,i+s) for i,B in enumerate(F) for x in B}
assert slots(s,F) and not ham(s+len(F),A)
print(f"Checked {cases} exact split projections ({observed} Hamiltonian), "
      f"{flowcases} localized two-slot demands and one literal additive-slack obstruction.")

laminar=0
for size in range(3,7):
    leaves=[{i} for i in range(size)]
    lam=list(leaves);Q=list(leaves)
    while len(Q)>1:
        X=Q.pop(0)|Q.pop(0)
        Q.append(X);lam.append(X)
    s=size
    for _ in range(130):
        F=[set(rng.choice(lam)) for i in range(rng.randint(1,s))]
        S=set(range(s))
        if any(len(B)<sum(D<=B for D in F)+1 for B in lam if B!=S and B in F):continue
        A=set(combinations(range(s),2))|{(x,i+s) for i,B in enumerate(F) for x in B}
        assert ham(s+len(F),A)
        laminar+=1
print(f"Checked {laminar} literal laminar split cycles.")
