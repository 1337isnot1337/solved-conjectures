from itertools import combinations
from random import Random
def c(G,V):
    V=set(V);ans=0
    while V:
        todo=[V.pop()];ans+=1
        while todo:
            Z=G[todo.pop()]&V
            V-=Z;todo+=list(Z)
    return ans
def subsets(n):
    return [set(i for i in range(n) if m>>i&1) for m in range(1<<n)]
r=Random(390)
for trial in range(320):
    n=r.randrange(1,5);q=r.randrange(1,5);t=r.randrange(1,4)
    H=[set() for _ in range(n)]
    for i,j in combinations(range(n),2):
        if j==i+1 or r.random()<.4:H[i].add(j);H[j].add(i)
    J=[s.copy() for s in H]+[set(range(n,n+q))-{i} for i in range(n,n+q)]
    for i in range(n):
        for j in range(n,n+q):
            if r.random()<.5:J[i].add(j);J[j].add(i)
    d=max([0]+[t*c(H,A)-(n-len(A)) for A in subsets(n) if c(H,A)>=2])
    pred=q>=d
    for A in subsets(n)[1:]:
        B=set().union(*(J[i] for i in A))-A
        pred &= len(B-set(range(n)))>=min(q,t+t*c(H,A)-len(B&set(range(n))))
    actual=all(c(J,A)<=1 or n+q-len(A)>=t*c(J,A) for A in subsets(n+q))
    assert bool(pred)==actual
print('320 exact actual-port cut equivalences')

for t in [2,3,4]:
    n=t*t;R=t-1;full=(1<<n)-1
    H=[{j for j in range(n) if 0<min((i-j)%n,(j-i)%n)<=R} for i in range(n)]
    adj=[sum(1<<j for j in s) for s in H]
    def cc(m):
        k=0
        while m:
            q=m&-m;m^=q;k+=1
            while q:
                v=q&-q;q^=v;z=adj[v.bit_length()-1]&m;m^=z;q|=z
        return k
    best=0
    for A in range(1,full+1):
        k=cc(A);best=max(best,t*k-n+A.bit_count());nb=0;m=A
        while m:
            v=m&-m;m^=v;nb|=adj[v.bit_length()-1]
        assert 2*A.bit_count()>=t*(k+1)-(nb&~A).bit_count()
    assert best==t
print('3 completely enumerated cycle-power charge and retained-port thresholds')

for t in [2,3,5]:
    g=2*t-1
    for rep in range(40):
        m=r.randrange(max(2*t,9),max(2*t,9)+8);N=m*g;rad=6*t
        H=[{j for j in range(N) if 0<min((i-j)%N,(j-i)%N)<=rad}
           |{N+i//g} for i in range(N)]
        H += [set(range(g*i,g*(i+1))) for i in range(m)]
        G=[X.copy() for X in H]+[set(range(N+m,N+2*m))-{N+m+i}|{N+i} for i in range(m)]
        for i in range(m):G[N+i].add(N+m+i)
        for trial in range(18):
            mode=r.randrange(5)
            if mode==0:
                U=set(range(N))
            elif mode==1:
                U=set().union(*(set(range(g*j,g*(j+1))) for j in range(m) if r.random()<.7))
            elif mode==2:
                U={(r.randrange(N)+j)%N for j in range(r.randrange(N))}
            elif mode==3:
                offset=r.randrange(N);step=max(1,N//3)
                U={(offset+j*step+w)%N for j in range(3) for w in range(min(rad,step-1))}
            else:
                prob=r.random();U={j for j in range(N) if r.random()<prob}
            U|={N+i for i in range(m) if r.random()<.5}
            Z=set(range(N+m))-U
            assert t*c(H,Z)-len(U)<=t
            W=U|{N+m+i for i in range(m) if r.random()<.5}
            Z=set(range(N+2*m))-W
            k=c(G,Z)
            assert k<=1 or len(W)>=t*k
            assert all(len(H[N+i])==2*t-1 for i in range(m))
print('2160 bounded-degree wing charge/cut checks')

from itertools import permutations
for case in range(240):
    s=r.randrange(4,8); slots=list(range(s))
    order=slots[:];r.shuffle(order)
    edges={frozenset(order[2*i:2*i+2]) for i in range(r.randrange(1,s//2+1))}
    B=set(r.sample(slots,r.randrange(1,s+1)))
    a=sum(E<=B for E in edges)
    cross=sum(len(E&B)==1 for E in edges)
    rho=0 if len(B)==s else max(1,(cross+1)//2)
    best=-1;witness=None
    for L in permutations(slots[1:]):
        A=(0,)+L
        cycle={frozenset((x,y)) for x,y in zip(A,A[1:]+A[:1])}
        if edges<=cycle:
            v=sum(E<=B for E in cycle-edges)
            if v>best:best=v;witness=A
    assert witness and best==len(B)-a-rho
    cycle=[]
    room=best
    edge_set=set()
    for x,y in zip(witness,witness[1:]+witness[:1]):
        cycle.append(x)
        edge_set.add(frozenset((x,y)))
        if frozenset((x,y)) in edges:
            w=('anchored',x);cycle.append(w)
            edge_set.update([frozenset((x,w)),frozenset((w,y))])
        elif x in B and y in B:
            w=('inserted',x);cycle.append(w)
            edge_set.update([frozenset((x,w)),frozenset((w,y))]);room-=1
    assert room==0 and len(cycle)==len(set(cycle))==s+len(edges)+best
    assert all(frozenset((x,y)) in edge_set for x,y in zip(cycle,cycle[1:]+cycle[:1]))
print('240 exhaustive maximum common-port-gap instances with literal insertions')

def model(S,Q,edges):
    F=set(Q)|{frozenset(S)}|{frozenset([x]) for x in S}
    root=frozenset(S)
    a=lambda B: sum(e<=B for e in edges)
    cB=lambda B:sum(len(e&B)==1 for e in edges)
    D=lambda B:sum(k for P,k in Q.items() if P<=B)
    if len(S)-len(edges)<D(root): return False
    adj={B:set() for B in F}
    def edge(A,B):adj[A].add(B);adj[B].add(A)
    for e in edges:
        x,y=tuple(e);edge(frozenset([x]),frozenset([y]))
    for B in F-{root}:
        c_=cB(B);U=len(B)-a(B)-D(B)
        if U<max(1,(c_+1)//2):return False
        if c_==0 or c_%2 or U>=c_//2+1:
            P=min((A for A in F if B<A),key=len);edge(B,P)
    todo=[frozenset([min(S)])];seen=set(todo)
    while todo:
        for B in adj[todo.pop()]-seen:seen.add(B);todo.append(B)
    return all(frozenset([x]) in seen for x in S)

def brute(S,Q,edges):
    root=min(S)
    for L in permutations(S-{root}):
        A=(root,)+L;allE={frozenset((i,j)) for i,j in zip(A,A[1:]+A[:1])}
        if not edges<=allE:continue
        L=allE-edges
        if all(sum(e<=B for e in L)>=sum(p for C,p in Q.items() if C<=B) for B in Q):
            return True
    return False

for _ in range(330):
    n=r.randrange(4,8);S=set(range(n));labels=list(S);r.shuffle(labels)
    edges={frozenset(labels[2*i:2*i+2]) for i in range(r.randrange(n//2+1))}
    def split(L):
        if len(L)<2:return []
        k=r.randrange(1,len(L))
        return [frozenset(L),*split(L[:k]),*split(L[k:])]
    Q={B:r.randrange(0,3) for B in split(list(S))}
    assert model(S,Q,edges)==brute(S,Q,edges)
S=set(range(8))
edges=set(map(frozenset,[(0,4),(1,5),(2,6),(3,7)]))
Q={frozenset(range(j)):1 for j in [2,4,6]}
assert not model(S,Q,edges) and not brute(S,Q,edges)
Q[frozenset(range(2))]=0
assert model(S,Q,edges) and brute(S,Q,edges)
print('330 exact laminar-route criteria and a disconnected baseline obstruction with a repair')
