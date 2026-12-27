"""Small finite checks for PROOF.md. They illustrate the lemmas and prove nothing.

1. Lemma 9: e(1), f(u) (p odd) or e(1), e(u), f(u), f(u^2) (p = 2) generate I modulo u^m, by orders.
2. Lemma 6: with one spare generator all generating tuples of a small p-group are connected by transvections.
3. Lemma 7: the map W -> W* on words is injective.
"""
import itertools,sys
def iw(p,m,gens):
    # polys as tuples length m
    def mul(a,b):
        r=[0]*m
        for i,x in enumerate(a):
            if x:
                for j in range(m-i): r[i+j]=(r[i+j]+x*b[j])%p
        return tuple(r)
    def add(a,b): return tuple((x+y)%p for x,y in zip(a,b))
    def mm(A,B): return (add(mul(A[0],B[0]),mul(A[1],B[2])),add(mul(A[0],B[1]),mul(A[1],B[3])),add(mul(A[2],B[0]),mul(A[3],B[2])),add(mul(A[2],B[1]),mul(A[3],B[3])))
    def mon(k): return tuple(1 if i==k else 0 for i in range(m))
    z=(0,)*m; o=mon(0)
    G=[]
    for t,k in gens: G.append((o,mon(k),z,o) if t=='U' else (o,z,mon(k),o))
    e=(o,z,z,o); S={e}; fr=[e]
    while fr:
        n=[]
        for A in fr:
            for g in G:
                B=mm(A,g)
                if B not in S: S.add(B); n.append(B)
        fr=n
    return len(S)
for p,m in ((3,2),(3,3),(3,4),(5,2),(5,3)):
    assert iw(p,m,[('U',0),('L',1)])==p**(3*(m-1)+1),(p,m)
for m in (2,3,4,5):
    assert iw(2,m,[('U',0),('U',1),('L',1),('L',2)])==2**(3*(m-1)+1),m
print('Lemma 9: orders agree')
# (2): p-groups as permutation closure
def group(gens):
    e=tuple(range(len(gens[0]))); S={e}; fr=[e]
    while fr:
        n=[]
        for a in fr:
            for g in gens:
                b=tuple(g[i] for i in a)
                if b not in S: S.add(b); n.append(b)
        fr=n
    return sorted(S)
def nielsen(gens,r):
    G=group(gens); idx={g:i for i,g in enumerate(G)}; N=len(G)
    M=[[idx[tuple(b[i] for i in a)] for b in G] for a in G]; e=idx[tuple(range(len(gens[0])))]
    inv=[next(j for j in range(N) if M[i][j]==e) for i in range(N)]
    def span(t):
        S={e}; fr=[e]
        while fr:
            n=[]
            for a in fr:
                for g in t:
                    b=M[a][g]
                    if b not in S: S.add(b); n.append(b)
            fr=n
        return len(S)
    T=[t for t in itertools.product(range(N),repeat=r) if span(t)==N]; left=set(T); orb=0
    while left:
        orb+=1; s=left.pop(); st=[s]
        while st:
            t=st.pop()
            for i in range(r):
                for j in range(r):
                    if i!=j:
                        for x in (M[t[i]][t[j]],M[t[i]][inv[t[j]]],M[t[j]][t[i]],M[inv[t[j]]][t[i]]):
                            u=t[:i]+(x,)+t[i+1:]
                            if u in left: left.discard(u); st.append(u)
    return N,len(T),orb
D8=[(1,2,3,0),(0,3,2,1)]; Q8=[(1,2,3,0,5,6,7,4),(4,7,6,5,2,1,0,3)]
C4=[(1,2,3,0)]; C5=[(1,2,3,4,0)]; C9=[tuple((i+1)%9 for i in range(9))]
for name,gens,r in (('C5',C5,2),('C9',C9,2),('D8',D8,3),('Q8',Q8,3)):
    N,tuples,orbits=nielsen(gens,r); assert orbits==1,name
    print('Lemma 6:',name,'rank',r,'generating tuples',tuples,'one orbit')
# (3)
bad=0;tot=0
for a in range(0,5):
  for b in range(1,4):
    q=a+1; seen={}
    for pos in itertools.combinations(range(a+b),b):
        for xs in itertools.product((1,2,3),repeat=a):
            it=iter(xs); W=[0 if i in pos else next(it) for i in range(a+b)]
            Z=[]
            for c0 in W: Z+= [2]+[1]*q if c0==0 else [c0]
            Z=tuple(Z); tot+=1
            if Z in seen: bad+=1
            seen[Z]=W
assert bad==0
print('Lemma 7:',tot,'words, no collision')
