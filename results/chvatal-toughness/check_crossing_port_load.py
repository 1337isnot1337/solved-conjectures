from itertools import combinations
from random import Random

def directed_order(S,B):
    U=set(range(len(B)));O=[]
    while U:
        v=next((u for u in sorted(U) if B[u]==S or
             sum(bool(B[w]&B[u]) and not B[w]<=B[u] for w in U)<len(B[u])-sum(W<=B[u] for W in B)),None)
        if v is None:return None
        U.remove(v);O.append(v)
    return O[::-1]
def build(S,B,O):
    W=[[v] for v in sorted(S)]
    for j,u in enumerate(O):
        T=[i for i,P in enumerate(W) if P[0] in B[u] or P[-1] in B[u]]
        if len(T)<2:
            assert len(W)==1 and j==len(O)-1 and B[u]==S
            return W[0]+[len(S)+u]
        i,k=T[:2]
        P,Q=W[i],W[k]
        if P[-1] not in B[u]:P=P[::-1]
        if Q[0] not in B[u]:Q=Q[::-1]
        W=[R for h,R in enumerate(W) if h not in (i,k)]+[P+[len(S)+u]+Q]
    return [v for P in W for v in P]
def literal(n,E):
    A=[0]*n
    for a,b in E:A[a]|=1<<b;A[b]|=1<<a
    X={(1,0)}
    for _ in range(n-1):
        X={(M|1<<u,u) for M,v in X for u in range(n)
           if not (M>>u)&1 and (A[v]>>u)&1}
    return any(A[v]&1 for _,v in X)

def edge(a,b):return tuple(sorted((a,b)))
rng=Random(20261214)
tests=positive=crossing=exceptions=0;notnecessary=None
for _ in range(1800):
    s=rng.randint(3,7);S=set(range(s));p=rng.randint(1,s);n=s+p
    B=[set(rng.sample(range(s),rng.randint(1,s))) for j in range(p)]
    O=directed_order(S,B)
    E=set(combinations(range(s),2))|{(v,s+u) for u,A in enumerate(B) for v in A}
    if O is None:
        if notnecessary is None and literal(n,E):notnecessary=(s,[sorted(W) for W in B])
        continue
    C=build(S,B,O)
    assert sorted(C)==list(range(n)) and all(edge(a,b) in E for a,b in zip(C,C[1:]+C[:1]))
    positive+=1
    crossing+=any(B[i]&B[j] and not B[i]<=B[j] and not B[j]<=B[i] for i,j in combinations(range(p),2))
    if positive%17==0:
        assert literal(n,E);tests+=1
for _ in range(500):
    s=rng.randint(6,10);S=set(range(s));h=rng.randint(2,4);k=h-1
    B=[set(rng.sample(range(s),rng.randint(h+1,s))) for _ in range(k)]
    B+=[set(range(rng.randint(h+1,s))) for _ in range(rng.randint(1,s-k))]
    if any(len(A)-sum(W<=A for W in B)<h for A in B if A!=S):continue
    O=list(range(k))+sorted(range(k,len(B)),key=lambda u:len(B[u]))
    C=build(S,B,O);n=s+len(B);E=set(combinations(range(s),2))|{(v,s+u) for u,A in enumerate(B) for v in A}
    assert sorted(C)==list(range(n)) and all(edge(a,b) in E for a,b in zip(C,C[1:]+C[:1]))
    exceptions+=1
assert notnecessary is not None
print(f"Checked {positive} constructive closures of which {crossing} have genuine crossings, "
      f"{tests} independent exhaustive confirmations, and {exceptions} exceptional-order instances.")
print("The criterion is not necessary:",notnecessary)
