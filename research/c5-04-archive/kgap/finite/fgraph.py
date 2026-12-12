from itertools import product,permutations
from functools import lru_cache
import sys,time,math
from flint import fmpz_poly as P,ctx
ctx.prec=120
q=P([0,1]); c=2-q
letters=((1,1),(1,-1),(2,1),(2,-1),(3,-1))
Q=[q-q**m*c for m in range(10)]
T=time.process_time()

def codes(n):
    for f in product(range(n),repeat=n):
        if any(tuple(p[f[p.index(i)]] for i in range(n))<f for p in permutations(range(n))):continue
        for s in product(letters,repeat=n):
            yield f,s

def sigma(f,s,i):
    z=[]
    while i not in z:
        z.append(i);i=f[i]
    r=z.index(i)
    return tuple(s[j] for j in z[:r]),tuple(s[j] for j in z[r:])

@lru_cache(None)
def val(path):
    pre,cyc=path
    # v_i=(Q[m]-sgn v_j)/q^m
    a,b,k=P([0]),1,0
    for m,e in cyc:
        a=a*q**m+b*Q[m];b*=-e;k+=m
    d=q**k-b
    for m,e in pre[::-1]:
        a,d=Q[m]*d-e*a,d*q**m
    g=a.gcd(d)
    if g.degree()>0:a,d=a//g,d//g
    return a,d
@lru_cache(None)
def factors(key):
    pol=P(list(key))
    return [tuple(f.coeffs()) for f,_ in pol.factor()[1] if f.degree()>1 and abs(f[0])==1 and f[f.degree()]==1]
@lru_cache(None)
def graphpol(x,y):
    a,d=val(x);u,v=val(y)
    out=set()
    for k in range(1,8):
        X=(Q[k]*d+q**k*a)*v
        for s in (-1,1):out.update(factors(tuple((X+s*u*d).coeffs())))
    return out
@lru_cache(None)
def candidates(g):
    f=P(list(g))
    root=[z for z,_ in f.complex_roots()]
    r=[]
    for z in root:
        if not z.imag.is_zero() or not (z.real>math.sqrt(2) and z.real<1.618033988749895):continue
        # skip numerically certain Pisot or non-weak-Perron
        others=[abs(w)for w in root if not w.overlaps(z)]
        if all(t<1 for t in others) or any(t>z.real for t in others):continue
        r.append(float(z.real))
    return r
def ev(f,x):
    a=0.
    for t in reversed(f.coeffs()):a=a*x+float(t)
    return a
def check(X,g,x,bound):
    C=2-x
    vals=[ev(a,x)/ev(d,x) for a,d in map(val,X)]
    if min(vals)< -1e-7 or max(vals)>C+1e-7:return False
    if any(abs(v-w)<1e-8 for i,v in enumerate(vals) for w in vals[:i]):return False
    for v in vals:
        for t in [C+v,C-v]:
            if abs(t)<1e-9:continue
            for m in range(1,120):
                t*=x
                if x-t<=C+1e-8:break
            if not any(abs(abs(x-t)-w)<1e-6 for w in vals):return False
    return True
def search(n):
    cnt=cnt1=cnt2=cnt3=0
    for f,s in codes(n):
        cnt+=1
        if s.count((1,-1)) and any(m==3 for m,b in s):continue
        X=[sigma(f,s,i)for i in range(n)]
        if len(set(X))<n:continue
        marked=set()
        for i,(m,e) in enumerate(s):
            if (m,e) in ((2,1),(3,-1)):marked.add(i)
            if (m,e)==(1,-1):marked.add(f[i])
        if not marked:continue
        cnt1+=1
        G=None
        for i in sorted(marked):
            H=set().union(*(graphpol(X[i],y)for y in X))
            G=H if G is None else G&H
            if not G:break
        cnt2+=len(G)
        for g in G:
            for x in candidates(g):
                cnt3+=1
                if check(X,g,x,n):print('FOUND',n,f,s,g,x,flush=True)
    print(n,cnt,cnt1,cnt2,cnt3,'pairs',graphpol.cache_info(),'roots',candidates.cache_info(),'cpu',time.process_time()-T,flush=True)
if __name__=='__main__':
    for nn in sys.argv[1:]:search(int(nn))

