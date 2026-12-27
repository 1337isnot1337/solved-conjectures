import sys,time
import numpy as np
from math import lgamma,log,pi,sqrt
t0=time.time()
try:
    from scipy.optimize import linprog
except Exception as e: linprog=None; print('no scipy',e)
def best(points,degs,f):
    # min sup |f - sum of homogeneous parts| over a grid, d=2
    cols=[]
    for n in degs:
        for j in range(n+1): cols.append(points[:,0]**(n-j)*points[:,1]**j)
    A=np.array(cols).T; s=np.abs(A).max(0); A=A/s
    # orthogonalise for conditioning
    q,_=np.linalg.qr(A); m=q.shape[1]; q=q*sqrt(len(points))
    c=np.zeros(m+1); c[-1]=1; o=-np.ones((len(points),1))
    r=linprog(c,A_ub=np.vstack([np.hstack([q,o]),np.hstack([-q,o])]),b_ub=np.concatenate([f,-f]),bounds=[(None,None)]*m+[(0,None)],method='highs')
    return r.x[-1] if r.status==0 else None
def poly(verts,k):
    v=np.array(verts,float); out=[]
    for i in range(len(v)):
        a,b=v[i],v[(i+1)%len(v)]
        t=(1-np.cos(np.linspace(0,pi,k,endpoint=False)))/2
        out.append(a+(b-a)*t[:,None])
    return np.vstack(out)
which=sys.argv[1]
if which=='nonsym':
    th=np.linspace(0,2*pi,400,endpoint=False)
    for a in (0.3,1.7):
        P=np.c_[a+np.cos(th),np.sin(th)]; c=1-a*a
        L=lambda x:-2*a*x[:,0]/c; Q=lambda x:(x**2).sum(1)/c
        # recursion from the proof
        u,v=np.ones(len(P)),np.zeros(len(P))
        for n in range(12): u,v=u*L(P)+v,u*Q(P)
        print('ball a',a,'max|u+v-1|',np.abs(u+v-1).max())
    tri=poly([(1,0),(-.5,.9),(-.5,-.9)],70); sq=poly([(1,0),(0,1),(-1,0),(0,-1)],50)
    for n in (4,8,12,16):
        print('n',n,'triangle',best(tri,[n,n+1],np.ones(len(tri))),'square',best(sq,[n,n+1],np.ones(len(sq))),'%.1fs'%(time.time()-t0),flush=True)
if which=='nonconvex':
    for d in (2,3,5):
        rng=np.random.default_rng(1); m=1/(4*(d-1)); X=rng.uniform(-1.5,1.5,(400000,d-1)); r=np.abs(X).max(1); phi=1+m*np.maximum(r-1,0)
        q=lambda x1,X:x1**2-(X**2).sum(1)/(4*(d-1))
        side=X.copy(); j=rng.integers(0,d-1,len(X)); side[np.arange(len(X)),j]=1.5*np.sign(side[np.arange(len(X)),j]); x1=rng.uniform(-1,1,len(X))*(1+m*.5)
        far=np.sqrt((X**2).sum(1))>.2
        print('d',d,'top q max off centre',q(phi,X)[far].max(),'min',q(phi,X).min(),'sides',q(x1,side).min(),q(x1,side).max())
    # planar limit: error of h_2n against psi on the boundary
    s=np.linspace(-.2,.2,801); psi=np.maximum(0,1-np.abs(s)/.2); t=np.linspace(-1.5,1.5,1201); ph=1+.25*np.maximum(np.abs(t)-1,0)
    for n in (100,400,1600,6400):
        z=np.linspace(-1,1,20001); cn=1/(np.sum((1-z*z/4)**n)*(z[1]-z[0]))
        h=cn*np.array([np.sum(psi*(p*p-(tt-p*s)**2/4)**n)*(s[1]-s[0]) for p,tt in zip(ph,t)])
        print('planar n',n,'sup error',np.abs(h-np.maximum(0,1-np.abs(t)/.2)*(np.abs(t)<1)).max())
if which=='lalpha':
    al=1/sqrt(2); g=lambda q:np.maximum(0,q.min(-1)-.1)**2*100
    G=lambda q:(pi*al)*np.sqrt(q.prod(-1)); rng=np.random.default_rng(2)
    qs=np.vstack([rng.dirichlet([1,1,1],60),[[1/3,1/3,1/3],[.5,.5,0],[.2,.3,.5]]])
    for n in (50,200,800):
        i,j=np.meshgrid(np.arange(1,n),np.arange(1,n)); ok=i+j<n; T=np.c_[i[ok],j[ok],n-i[ok]-j[ok]]/n
        gt=g(T); keep=gt>0; T=T[keep]; w=gt[keep]/G(T); err=0
        for q in qs:
            with np.errstate(divide='ignore'): D=(T*np.log(T/q)).sum(1)
            err=max(err,abs((w*np.exp(-2*n/al*D)).sum()/n-g(q)))
        print('n',n,'max error',err)
if which=='lower':
    for nm,ver in (('square',[(1,0),(0,1),(-1,0),(0,-1)]),('hexagon',[(1,0),(.5,.866),(-.5,.866),(-1,0),(-.5,-.866),(.5,-.866)])):
        P=poly(ver,90); P=P[:len(P)//2]
        for n in (4,8,16,24,32):
            e=best(P,[n],np.ones(len(P))); print(nm,'N',n,'error',e,'error*log N',None if e is None else e*log(n),'%.1fs'%(time.time()-t0),flush=True)
if which=='rate':
    # l_4 ball in the plane: C^2 with zero curvature at four points
    k=3; R=4*1.2; pn=lambda x:(np.abs(x)**4).sum(-1)**.25
    th=np.linspace(0,2*pi,40000,endpoint=False); Y=np.c_[np.cos(th),np.sin(th)]; Y=Y/pn(Y)[:,None]
    dS=np.linalg.norm(np.roll(Y,-1,0)-np.roll(Y,1,0),axis=1)/2; nu=np.sign(Y)*np.abs(Y)**3
    f=lambda x:np.abs(x[...,0]*x[...,1]-.2)
    def lQ(r,M):
        s=r/R; small=s<=1; o=np.empty_like(s)
        phi=np.arcsin(np.minimum(s,1)); a=np.abs(np.sin(M*phi));
        with np.errstate(divide='ignore',invalid='ignore'):
            o[small]=np.where(s[small]<1e-9,0,np.log(a[small]/(M*s[small])))
            u=np.arccosh(np.maximum(s,1)); o[~small]=(M*u+np.log1p(np.exp(-2*M*u))-log(2)-np.log(M*s))[~small]
        return 2*k*o
    xs=Y[::611]
    for n in (60,120,240,480,960):
        M=int(n//(2*k)); M-=1-M%2; z=np.linspace(-.5,.5,40001); Ga=np.exp(lQ(np.abs(z),M)).sum()*(z[1]-z[0]); e=0
        for x in xs:
            a=nu@x; r=np.linalg.norm(x-a[:,None]*Y,axis=1)/np.maximum(np.abs(a),1e-300)
            K=np.exp(2*n*np.log(np.maximum(np.abs(a),1e-300))+lQ(r,M)); e=max(e,abs((f(Y)*K*dS).sum()/(2*Ga)-f(x)))
        print('n',n,'M',M,'error',e,'n*error',n*e,'%.1fs'%(time.time()-t0),flush=True)
