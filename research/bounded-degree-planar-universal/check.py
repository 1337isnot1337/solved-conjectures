"""Numerical test of Lemma 1, the packing and the rounding step on random planar graphs (standard library only)."""
import math,random,sys,time
def faces(rot):
    nxt={}
    for v,r in rot.items():
        for i,u in enumerate(r): nxt[(u,v)]=(v,r[(i+1)%len(r)])   # arrive at v from u, leave along the next edge
    seen=set(); F=[]
    for e in nxt:
        if e in seen: continue
        f=[]; x=e
        while x not in seen: seen.add(x); f.append(x[0]); x=nxt[x]
        F.append(f)
    return F
def check_map(rot):
    E=sum(map(len,rot.values())); assert E%2==0; E//=2
    for v,r in rot.items(): assert len(set(r))==len(r) and v not in r and all(v in rot[u] for u in r)
    assert len(rot)-E+len(faces(rot))==2
def rand_planar(n,Dmax,rng):
    rot={0:[1,2],1:[2,0],2:[0,1]}
    for v in range(3,n):                       # insert v in a random face, joined to 1..3 distinct corners
        F=[f for f in faces(rot)]; rng.shuffle(F)
        for f in F:
            idx=[i for i in range(len(f)) if len(rot[f[i]])<Dmax]
            pick=[]
            for i in rng.sample(idx,len(idx)):
                if f[i] not in [f[j] for j in pick]: pick.append(i)
                if len(pick)==rng.choice((1,2,2,3)): break
            if pick: break
        if not pick: break                     # every corner is saturated: stop growing
        pick.sort(); rot[v]=[]
        for i in pick:
            x=f[i]; prev=f[i-1]; r=rot[x]; r.insert(r.index(prev)+1,v)
        rot[v]=[f[i] for i in reversed(pick)]
    check_map(rot); return rot
def ins(rot,x,after,new):
    r=rot[x]; r.insert(r.index(after)+1,new)
def fill(rot0):
    rot={v:list(r) for v,r in rot0.items()}; N=[max(rot)+1]
    def new(): N[0]+=1; rot[N[0]-1]=[]; return N[0]-1
    centre=None
    for f in faces(rot0):
        l=len(f); assert l>=3
        c=[new() for _ in range(l)]
        # corner i of the walk sits between f[i-1] and f[i+1]; new edges to c[i-1], c[i] go in that corner
        for i in range(l):
            x=f[i]; j=rot[x].index(f[i-1]); rot[x][j+1:j+1]=[c[i-1],c[i]]
        for i in range(l): rot[c[i]]=[c[(i+1)%l],f[(i+1)%l],f[i],c[i-1]]   # the inner side follows c[i-1]
        cyc=c
        while len(cyc)>=6:
            m=len(cyc); h=(m+1)//2; d=[new() for _ in range(h)]
            out=[[cyc[(2*j+t)%m] for t in range(3)] for j in range(h)]
            if m%2: out[h-1]=[cyc[m-1],cyc[0]]
            for i in range(m):
                a=[d[j] for j in range(h) if cyc[i] in out[j]]
                if len(a)==2 and i==0: a=[d[h-1],d[0]]
                rot[cyc[i]]+=a
            for j in range(h): rot[d[j]]=[d[(j+1)%h]]+out[j][::-1]+[d[j-1]]
            cyc=d
        z=new(); rot[z]=list(reversed(cyc))
        for x in cyc: rot[x].append(z)
        centre=(z,cyc[0],cyc[1])
    return rot,centre
def ang(a,b,c): return math.acos(max(-1,min(1,((a+b)**2+(a+c)**2-(b+c)**2)/(2*(a+b)*(a+c)))))
def pack(rot,outer,tol=1e-10):
    r={v:1.0 for v in rot}; inner=[v for v in rot if v not in outer]
    for it in range(20000):
        err=0
        for v in inner:
            R=rot[v]; k=len(R); s=sum(ang(r[v],r[R[i]],r[R[(i+1)%k]]) for i in range(k)); err=max(err,abs(s-2*math.pi))
            b=math.sin(s/(2*k)); g=math.sin(math.pi/k); rr=b/(1-b)*r[v] if b<1 else 1e9
            r[v]=(1-g)/g*rr
        if err<tol: break
    pos={}; a,b,c=outer; v0=next(v for v in inner if a in rot[v])
    pos[v0]=0j; u=rot[v0][0]; pos[u]=complex(r[v0]+r[u],0); todo=[v0]; done=set()
    while todo:
        v=todo.pop()
        if v in done or v in outer: continue
        done.add(v); R=rot[v]; k=len(R); i0=next(i for i in range(k) if R[i] in pos); t=math.atan2((pos[R[i0]]-pos[v]).imag,(pos[R[i0]]-pos[v]).real)
        for s in range(k):
            u=R[(i0+s)%k]; w=R[(i0+s+1)%k]; t+=ang(r[v],r[u],r[w])
            if w not in pos: pos[w]=pos[v]+(r[v]+r[w])*complex(math.cos(t),math.sin(t))
            todo.insert(0,w)
    return r,pos,err,it
def main():
    mode=sys.argv[2]; rng=random.Random(20261227); t0=time.time(); worst=0; runs=0; maxc=0
    while time.time()-t0<float(sys.argv[1]):
        Dm=rng.choice((3,3,4,5,6)); n=rng.randrange(4,70 if mode=='map' else 14); G=rand_planar(n,Dm,rng); T,out=fill(G)
        Dm=max(map(len,G.values())); check_map(T); F=faces(T); assert all(len(f)==3 for f in F)
        assert max(map(len,T.values()))<=max(3*Dm,7); assert not set(out)&set(G); assert any(set(f)==set(out) for f in F)
        assert all(u in T[v] for v in G for u in G[v])
        if mode=='map': runs+=1; continue
        r,p,err,it=pack(T,out); assert err<1e-9
        V=list(T);
        for i,u in enumerate(V):
            for v in V[:i]:
                gap=(abs(p[u]-p[v])-r[u]-r[v])/min(r[u],r[v])
                assert gap>-1e-2,(gap,err)
                if v in T[u]: assert abs(gap)<1e-2,(gap,err)
        w=rng.choice(list(G)); s=r[w]; phi={}
        for v in G:
            R=r[v]/s*(1+1e-12); z=(p[v]-p[w])/s; k=math.floor(math.log2(R)); phi[v]=(k,math.floor(z.real/2**k),math.floor(z.imag/2**k))
        assert len(set(phi.values()))==len(phi) and phi[w]==(0,0,0)
        rho=min(r[u]/r[v] for v in G for u in T[v]); c=math.ceil(math.log2(1/rho))+1
        for v in G:
            for u in G[v]:
                (k,a,b),(l,a2,b2)=phi[u],phi[v]; K=max(k,l); q=max(abs(2.0**k*a-2.0**l*a2),abs(2.0**k*b-2.0**l*b2))/2**K
                assert abs(k-l)<=c and q<=5; worst=max(worst,q)
        runs+=1; maxc=max(maxc,c)
    print("graphs tested",runs,"largest quotient in (1)",round(worst,3),"(bound 5); largest c",maxc,"; seconds",round(time.time()-t0,1))
main()
