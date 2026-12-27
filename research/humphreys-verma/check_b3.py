"""Type B3 at p = 3. Check projective endomorphism characters and potential H^2 factors."""
from functools import cache
from itertools import product
from collections import defaultdict

# Fundamental weight coordinates. Orthogonal coordinates in ortho are doubled.
roots = ((2, -1, 0), (-1, 2, -2), (0, -1, 2))
zero=(0,0,0)
rho=(1,1,1)
delta=(2,2,2)
allowed=list(product(range(3),repeat=3))


def plus(a,b):
    return a[0]+b[0],a[1]+b[1],a[2]+b[2]


def minus(a,b):
    return a[0]-b[0],a[1]-b[1],a[2]-b[2]


def times(c,v):
    return c*v[0],c*v[1],c*v[2]


def bits(v):
    while v:
        x=v&-v
        yield x.bit_length()-1
        v-=x


def add(x,y):
    a,b=x
    c,d=y
    return ((a&~(c|d))|(c&~(a|b))|(b&d),
            (b&~(c|d))|(d&~(a|b))|(a&c))


nul=(0,0)


def action(M,x):
    s=nul
    for j in bits(x[0]): s=add(s,M[j])
    for j in bits(x[1]): s=add(s,M[j][::-1])
    return s


def single(i,c=1):
    if c%3==1: return 1<<i,0
    if c%3==2: return 0,1<<i
    return nul


def reduce_v(P,x,dim):
    y=nul
    while x!=nul:
        bit=(x[0]|x[1]).bit_length()-1
        if bit not in P:
            z=add(single(dim),y[::-1])
            if x[1]>>bit: x,z=x[::-1],z[::-1]
            P[bit]=x,z
            return single(dim),True
        a,b=P[bit]
        if x[1]>>bit: a,b=a[::-1],b[::-1]
        x=add(x,a[::-1])
        y=add(y,b)
    return y,False


def restricted(top):
    """In a restricted simple, simultaneous raising is injective below the top."""
    E={top:[[nul] for _ in roots]}
    F={}
    dims={top:1}
    layers={top}
    while layers:
        targets={minus(w,r) for w in layers for r in roots}
        nxt=set()
        for x in targets:
            higher=[plus(x,r) for r in roots]
            widths=[dims.get(w,0) for w in higher]
            shifts=(0,widths[0],widths[0]+widths[1])
            P={}
            L=[[],[],[]]
            for i,w in enumerate(higher):
                if not widths[i]: continue
                F[w,i]=cols=[]
                for j in range(widths[i]):
                    vec=[]
                    a=b=0
                    for t,r in enumerate(roots):
                        if not widths[t]:
                            v=nul
                        else:
                            e=E[w][t][j]
                            v=action(F[plus(w,r),i],e) if e!=nul else nul
                            if i==t: v=add(v,single(j,w[i]))
                        vec.append(v)
                        assert (v[0]|v[1]).bit_length()<=widths[t] and not v[0]&v[1]
                        a|=v[0]<<shifts[t]
                        b|=v[1]<<shifts[t]
                    val,new=reduce_v(P,(a,b),len(P))
                    cols.append(val)
                    if new:
                        for t in range(3): L[t].append(vec[t])
            if P:
                assert x not in dims
                dims[x]=len(P)
                E[x]=L
                nxt.add(x)
        layers=nxt
    assert all(dims[minus(w,times(w[i],r))]==n for w,n in dims.items() for i,r in enumerate(roots))
    return dims


def ortho(w):
    a,b,c=w
    return 2*a+2*b+c,2*b+c,c


def height(w):
    a,b,c=ortho(w)
    return 4*a+3*b+2*c


def reflect(v,i):
    return minus(v,times(v[i],roots[i]))


@cache
def orbit(v):
    seen={v:1}
    stack=[v]
    for x in stack:
        for i in range(3):
            y=reflect(x,i)
            if y not in seen:
                seen[y]=-seen[x]
                stack.append(y)
    return seen


def mul(a,b):
    out=defaultdict(int)
    for (i,j,k),x in a.items():
        for (r,s,t),y in b.items(): out[i+r,j+s,k+t]+=x*y
    return {w:n for w,n in out.items() if n}


def incr(x,y,m=1):
    for k,v in y.items():
        n=x.get(k,0)+v*m
        if n: x[k]=n
        else: x.pop(k,None)


def weil(x):
    # A Weyl coefficient at a missing dominant weight can be negative.
    part=defaultdict(int)
    for w,m in x.items():
        for v,s in den.items():
            y=plus(w,v)
            if min(y)>0: part[minus(y,rho)]+=m*s
    return {w:n for w,n in part.items() if n}



def weyl_dim(w):
    def d(r):
        a,b,c=ortho(r)
        return a*b*c*(a*a-b*b)*(a*a-c*c)*(b*b-c*c)
    a=d(plus(w,rho))
    b=d(rho)
    assert not a%b
    return a//b


def name(w):
    return ''.join(map(str,w))


def vac(y):
    return tuple(t%3 for t in y)


def rescale(w):
    return tuple(v//3 for v in w)


def twist(x):
    return {times(3,w):n for w,n in x.items()}


def simple(w):
    if w in simples: return simples[w]
    return mul(simples[vac(w)],twist(simple(rescale(w))))


def comp(a):
    x=a.copy()
    out={}
    while x:
        w=max(x,key=height)
        assert min(w)>=0
        n=x[w]
        out[w]=n
        incr(x,simple(w),-n)
    return out


@cache
def ordinary(w):
    """Weyl character by triangular inversion in the simple basis."""
    x=simple(w).copy()
    wt=weil(x)
    assert wt.pop(w)==1
    for v,n in wt.items(): incr(x,ordinary(v),-n)
    assert sum(x.values())==weyl_dim(w)
    return x


def projected_product(left,right):
    """Keep ordinary Weyl numerators at 3 times regular dominant weights."""
    parts=defaultdict(int)
    by_residue=defaultdict(list)
    for x,n in left.items(): by_residue[vac(times(-1,x))].append((x,n))
    for y,m in right.items():
        for x,n in by_residue[vac(y)]:
            z=plus(x,y)
            if min(z)>0: parts[minus(rescale(z),rho)]+=n*m
    out={}
    for z,m in parts.items():
        if m: incr(out,ordinary(z),m)
    return out


def contraction_square(y):
    buckets=defaultdict(list)
    for u,n in y.items(): buckets[vac(u)].append((u,n))
    out=defaultdict(int)
    for v,m in y.items():
        for u,n in buckets[vac(times(-1,v))]:
            out[rescale(plus(u,v))]+=n*m
    return dict(out)


def check():
    global den,simples
    den=orbit(rho)
    assert len(den)==48
    order=sorted(allowed,key=height,reverse=True)
    simples={w:restricted(w) for w in order}
    assert sum(simples[delta].values())==3**9
    assert all(sum(s.values())<=weyl_dim(x) for x,s in simples.items())

    pos={r for a in roots for r in orbit(a) if height(r)>0}
    assert len(pos)==9
    ratio=den.copy()
    for r in pos:
        ratio=mul(ratio,{r:1,zero:-1,times(-1,r):1})

    quotients={}
    for i in order:
        y=simples[minus(delta,i)].copy()
        num=mul(den,y)
        for j in order:
            mult=projected_product(num,simples[j])
            if i==j:
                assert mult=={zero:1}
            elif mult:
                assert j in quotients and all(v>0 for v in comp(mult).values())
                incr(y,mul(twist(mult),quotients[j]),-1)
        assert y and all(v>0 for v in y.values())
        quotients[i]=y
    assert sum(sum(y.values())*sum(simples[i].values())
               for i,y in quotients.items())==3**12

    chains=[]
    for i in order:
        y=quotients[i]
        transpose=projected_product(ratio,{times(2,w):n for w,n in y.items()})
        skew=contraction_square(y)
        incr(skew,transpose,-1)
        assert all(n>0 and not n%2 for n in skew.values())
        skew={w:n//2 for w,n in skew.items()}
        factors=comp(skew)
        assert all(n>0 for n in factors.values())
        for w,n in factors.items():
            if w==zero: continue
            for u in comp(ordinary(w)):
                if u!=zero and u!=w and zero in comp(ordinary(u)):
                    chains.append((name(i),name(w),name(u),n))
        print(name(i),sum(simples[i].values()),sum(y.values()),sum(skew.values()))
    assert chains==[("000","004","020",2)], chains
    print("Only possible chain",chains)


if __name__=="__main__":
    check()
