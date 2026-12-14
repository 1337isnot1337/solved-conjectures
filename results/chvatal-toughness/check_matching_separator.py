"""Exact compressed checks for a matching inside the separator."""
from itertools import product
from random import Random

def pieces(n, labels):
    A=[]; mates=[]
    for kind,a,b in labels:
        if kind=="pair":
            j=len(A); A.extend(((a,),(b,)));mates.append((j,j+1))
        else:A.append((a,) if a==b else (a,b))
    E=[(n+i,v) for i, ns in enumerate(A) for v in ns]
    E.extend((n+i,n+j) for i,j in mates)
    return A,mates,E

def exact_tough(n,m,labels,t):
    A,mates,E=pieces(n,labels)
    d=n+len(A)
    for D in range(1<<n):
        weight=sum(m[v] for v in range(n) if D>>v&1)
        for P in range(1<<len(A)):
            paid=weight+P.bit_count()
            if paid>=t*(d-D.bit_count()-P.bit_count()):continue
            cuts=D|(P<<n)
            parent=list(range(d))
            def root(i):
                while parent[i]!=i:i=parent[i]
                return i
            for u,v in E:
                if not(cuts>>u&1) and not(cuts>>v&1):parent[root(u)]=root(v)
            cc=len({root(v) for v in range(d) if not(cuts>>v&1)})
            if cc>=2 and paid<t*cc:return False
    return True

def covers(n,m,labels):
    choices=[]
    for kind,a,b in labels:
        if kind=="pair":
            choices.append((((a,b),),((a,a),(b,b))))
        elif a==b:
            choices.append((((a,a),),))
        else:
            choices.append((((a,b),),((a,a),),((b,b),)))
    for E in product(*choices):
        ds=[0]*n;par=list(range(n))
        def root(i):
            while par[i]!=i:i=par[i]
            return i
        for L in E:
            for i,j in L:
                ds[i]+=1;ds[j]+=1;par[root(i)]=root(j)
        if all(2<=d<=2*a and d%2==0 for d,a in zip(ds,m)) and len({root(i) for i in range(n)})==1:return True
    return False

def main():
    rng=Random(821118)
    found=0
    for _ in range(90):
        n=rng.choice((2,3,4))
        m=[rng.randint(4,19) for i in range(n)]
        L=[]
        for j in range(rng.randint(4,9)):
            i=rng.randrange(n); k=rng.randrange(n)
            L.append(("pair" if rng.random()<.3 else "ordinary",i,k))
        if exact_tough(n,m,L,4):
            assert covers(n,m,L)
            found+=1
    for j in range(40):
        n=2
        m=[24+j%4,24+j%5]
        L=[("pair" if k<1+j%4 else "ordinary",0,1) for k in range(8+j%3)]
        assert exact_tough(n,m,L,4),(m,L)
        assert covers(n,m,L)
        found+=1
    # Unserved-edge charge checked on each pattern of requested ordinary/half/full atoms.
    for r,u,v in product(range(7),repeat=3):
        assert 4*(r+u+v)-u>=2*(2*r+u+v)
    print(f"Checked 130 exact compressed toughness instances ({found} qualifying quotients lifted) and 343 residual atom inequalities.")

if __name__=="__main__":
    main()
