from itertools import combinations, permutations
from functools import lru_cache

def edge(a,b):return tuple(sorted((a,b)))
def ham(n,E):
    A=[0]*n
    for a,b in E:A[a]|=1<<b;A[b]|=1<<a
    @lru_cache(None)
    def f(v,W):
        if W==(1<<n)-1:return bool(A[v]&1)
        N=A[v]&~W
        while N:
            j=N&-N;N-=j
            if f(j.bit_length()-1,W|j):return True
        return False
    return f(0,1)

count=0
for p in (1,2):
    h=1;q=3;s=q*p+h
    E=set(combinations(range(s),2))
    for i in range(q):
        for u in range(s+i*p,s+(i+1)*p):
            E|={(v,u) for v in list(range(i*p,(i+1)*p))+[s-1]}
    n=s+q*p
    assert not ham(n,E)
    for ab in combinations(range(n),2):
        if ab not in E:
            assert ham(n,E|{ab}),(p,ab)
            count+=1

def components(V,E):
    V=set(V);c=0
    while V:
        Q={V.pop()};c+=1
        while Q:
            H=({a for a,b in E if b in Q}|{b for a,b in E if a in Q})&V
            V-=H;Q=H
    return c
def defect(n,E,t):
    return max(t*components([u for u in range(n) if not (X>>u)&1],E)-X.bit_count()
               for X in range(1<<n))
def pc(n,E):
    return min(1+sum(edge(a,b) not in E for a,b in zip(P,P[1:])) for P in permutations(range(n)))
cuts=weak=strict=0
for n in range(1,6):
    es=list(combinations(range(n),2))
    for i in range(1<<len(es)):
        E={ab for j,ab in enumerate(es) if i>>j&1};p=pc(n,E)
        for t in (1,2):
            d=defect(n,E,t);dd=defect(n,E,t+1)
            assert dd>=d+1
            if p<d:continue
            P=[(X.bit_count(),components([u for u in range(n) if not (X>>u)&1],E))
               for X in range(1<<n)]
            # Enumerate two arbitrary shore deletions and charge the cost
            # of private ports plus the common h=t vertices.
            for x,c in P:
                for y,b in P:
                    assert t+2*p+x+y>=t*(1+c+b)
                    cuts+=1
            weak+=1;strict+=p>d
print(f"Checked {count} missing edges in literal maximal split examples, "
      f"{cuts} interface cut inequalities over {weak} small defects ({strict} strict).")
