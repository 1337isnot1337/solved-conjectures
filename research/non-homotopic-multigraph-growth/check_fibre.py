"""Random test of Lemma 3.3 (J empty): crossing numbers along paths in the fibre tree.

Curves on the sphere with punctures p_1..p_n and infinity are cyclic words in the free
group on x_1..x_n (x_i goes around p_i, x_1...x_n around infinity). z = p_1 is the moving point.
Crossing numbers are counted from linked lifts in the fat tree, not from the proof's formula.
"""
import random, sys, time
def red(w):
    o=[]
    for a in w:
        if o and o[-1]==-a: o.pop()
        else: o.append(a)
    return o
def cyc(w):
    w=red(w); i=0; j=len(w)-1
    while i<j and w[i]==-w[j]: i+=1; j-=1
    return w[i:j+1]
def sub(f,w):
    o=[]
    for a in w: o+= f[a] if a>0 else [-b for b in reversed(f[-a])]
    return red(o)
def sigma(i,n,s):
    f={k:[k] for k in range(1,n+1)}
    if s>0: f[i]=[i,i+1,-i]; f[i+1]=[i]
    else: f[i]=[i+1]; f[i+1]=[-(i+1),i,i+1]
    return f
def comp(f,g): return {k:sub(f,g[k]) for k in g}          # f after g
def ident(n): return {k:[k] for k in range(1,n+1)}
def braid(ws,n):
    f=ident(n)
    for i in ws: f=comp(f,sigma(abs(i),n,1 if i>0 else -1))
    return f
pos=lambda a: 2*abs(a)+(0 if a>0 else 1)                  # cyclic order x1,x1^-1,x2,x2^-1,...
def ccw(a,b,c):
    a,b,c=pos(a),pos(b),pos(c)
    return (a<b<c) or (b<c<a) or (c<a<b)
def inter(u,v):
    """number of linked pairs of lifts modulo the group; u, v cyclically reduced"""
    m,l=len(u),len(v); tot=0
    vi=[-a for a in reversed(v)]
    for i in range(m):
        am,ap=-u[i-1],u[i]
        for j in range(l):
            bm,bp=-v[j-1],v[j]
            if len({am,ap,bm,bp})==4 and ccw(ap,bm,am)!=ccw(ap,bp,am): tot+=1
        for w in (v,vi):
            for j in range(l):
                if w[j]!=ap or -w[j-1]==am: continue
                left=ccw(ap,-w[j-1],am); t=1
                while u[(i+t)%m]==w[(j+t)%l]:
                    t+=1
                    if t>m+l+2: raise RuntimeError('equal lines')
                back=-u[(i+t-1)%m]
                if left!=ccw(u[(i+t)%m],w[(j+t)%l],back): tot+=1
    return tot
def canon(w):
    w=cyc(w); vi=[-a for a in reversed(w)]
    return min(tuple(x[i:]+x[:i]) for x in (w,vi) for i in range(len(w)))
def run(seed,budget):
    rng=random.Random(seed); t0=time.time(); paths=trip=strict=skipped=0; maxi=0
    assert inter([1,2],[2,3])==2 and inter([1,2],[3,4])==0 and inter([1,2],[1,2,3])==0
    while time.time()-t0<budget:
        n=rng.choice([5,6]); a=rng.randint(3,n-1)
        GA=list(range(1,a+1)); GB=list(range(2,a+1))
        def L(j,s):
            g=list(range(1,j-1)); core=[s*(j-1)]*2
            for sg in (1,-1):
                f=braid([sg*x for x in g]+core+[-sg*x for x in reversed(g)],n)
                if j<=a or canon(sub(f,GB))==canon(GB): return f
            raise AssertionError
        def word(js):
            f=ident(n)
            for _ in range(rng.randint(1,2)): f=comp(f,L(rng.choice(js),rng.choice([1,-1])))
            return f
        nb=braid([rng.choice([1,-1])*rng.randint(1,n-1) for _ in range(rng.randint(2,9))],n)
        s=rng.randint(1,n-1); e=rng.randint(s+1,n if s>1 else n-1)
        N=cyc(sub(nb,list(range(s,e+1))))
        if len(N)>150: skipped+=1; continue
        assert inter(N,N)==0
        d=rng.randint(2,5); g=braid([],n); curves=[canon(GA)]
        for k in range(1,d+1):
            curves.append(canon(sub(g,GB if k%2 else GA)))
            f=word(list(range(a+1,n+1)) if k%2 else list(range(2,a+1)))
            assert canon(sub(f,GB if k%2 else GA))==canon(GB if k%2 else GA)
            g=comp(g,f)
        if any(len(c)>400 for c in curves) or any(curves[i]==curves[i+2] for i in range(d-1)): skipped+=1; continue
        assert inter(list(curves[-1]),list(curves[-1]))==0
        val=[inter(list(c),N) if canon(N)!=c else 0 for c in curves]
        paths+=1; maxi=max(maxi,max(val))
        for i in range(d-1):
            trip+=1
            if val[i]<val[i+1]:
                strict+=1
                if not val[i+1]<val[i+2]: print('COUNTEREXAMPLE',n,a,N,curves,val); return
        if max(val)>max(val[0],val[-1]): print('COUNTEREXAMPLE max',val); return
    print(f'seed {seed}: paths {paths}, triples {trip}, triples with a rise {strict}, skipped {skipped}, largest crossing number {maxi}, violations 0')
run(int(sys.argv[1]),float(sys.argv[2]))
