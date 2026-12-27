"""Numerical sanity check of the channel lemma and of the coefficient product formula (not part of the proof)."""
import numpy as np, sys
def channel(z, zeta, v, s0, w, m=6000):
    s1=s0+1/w; sg=s0+(np.arange(m)+.5)*(s1-s0)/m; vv=v(w*(sg-s0))*(1/m)      # w dsigma = dt
    x=1-z*np.conj(zeta); out=np.empty(len(z),complex)
    for i in range(0,len(z),400):
        out[i:i+400]=(vv[None,:]/(1+np.exp(sg)[None,:]*x[i:i+400,None])).sum(1)
    return out
def curve(s0,w,lam,L=1.0,r=.08):
    # base function: small disc radius .3 with outward normal u=1 at z=1; two channels at e^{+-i lam}, turning left/right
    f=lambda z:.3*(z-1)
    v=lambda e:(lambda t:L*np.exp(1j*e*np.minimum(L*t/r,np.pi/2)))
    # points on T, refined geometrically near both base points
    a=np.linspace(-np.log(.9*lam),s0+1/w+6,2500); y=np.exp(-a)
    th=np.concatenate([np.linspace(1.9*lam,np.pi,900),-np.linspace(1.9*lam,np.pi,900)[:-1],lam+y,lam-y,-lam+y,-lam-y,[lam,-lam]])
    th=np.unique(th); z=np.exp(1j*th)
    # 1 - z conj(zeta) must be accurate near zeta: use expm1
    F=f(z)
    s1=s0+1/w; m=5000; sg=s0+(np.arange(m)+.5)*(s1-s0)/m
    for e in (1,-1):
        x=-np.expm1(1j*(th-e*lam)); vv=v(e)(w*(sg-s0))/m
        G=np.empty(len(z),complex)
        for i in range(0,len(z),400): G[i:i+400]=(vv/(1+np.exp(sg)*x[i:i+400,None])).sum(1)
        F=F+G
    return th,F
def selfint(F):
    P=np.r_[F,F[:1]]; a=P[:-1]; b=P[1:]; n=len(a); c=0
    cr=lambda p,q:p.real*q.imag-p.imag*q.real
    for i in range(n):
        j=np.arange(i+2,n-(i==0));
        if len(j)==0: continue
        A,B,C,D=a[i],b[i],a[j],b[j]
        o1=cr(B-A,C-A); o2=cr(B-A,D-A); o3=cr(D-C,A-C); o4=cr(D-C,B-C)
        c+=np.count_nonzero((o1*o2<0)&(o3*o4<0))
    return c
for s0,w in ((5,.02),(5,.005),(7,.004)):
    th,F=curve(s0,w,.05); print('s0',s0,'w',w,'points',len(th),'self-intersections',selfint(F),'tips',np.round(F[[np.argmin(abs(th-.05)),np.argmin(abs(th+.05))]],3))
# product formula
rng=np.random.default_rng(1); lam=np.array([.31,.0423,.0057,.00091]); phi=.7; n=np.arange(1,4000)
S=0
import itertools
for e in itertools.product((1,-1),repeat=4):
    u=-1j*np.prod([1j*t for t in e[:3]]); S=S+np.exp(-1j*n*np.dot(e,lam))*u*np.exp(1j*e[3]*phi)
P=np.prod([2*abs(np.sin(n*l)) for l in lam[:3]],axis=0)*2*abs(np.cos(phi-n*lam[3]))
print('product formula max error',abs(abs(S)-P).max(),' ratio 4/(pi sqrt2) =',4/np.pi/2**.5)
