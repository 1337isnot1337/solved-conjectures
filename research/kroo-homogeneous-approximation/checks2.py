import numpy as np
from math import log
# C^2 body with zero curvature points: l_4 ball in the plane. Even Lipschitz f with corners.
k=3; pn=lambda x:(np.abs(x)**4).sum(-1)**.25; rho=2**.25; R=4*rho
f=lambda x:np.abs(np.abs(x[...,0]*x[...,1])-.2)
def lQ(r,M):
    s=r/R; phi=np.arcsin(np.minimum(s,1)); a=np.abs(np.sin(M*phi)); u=np.arccosh(np.maximum(s,1))
    with np.errstate(divide='ignore',invalid='ignore'):
        inn=np.where(s*M<1e-6,0,np.log(a/(M*s))); out=M*u+np.log1p(np.exp(-2*M*u))-log(2)-np.log(M*s)
    return 2*k*np.where(s<=1,inn,out)
def curve(t):
    c=np.c_[np.cos(t),np.sin(t)]; q=pn(c)[:,None]; y=c/q
    dc=np.c_[-np.sin(t),np.cos(t)]; g=np.sign(c)*np.abs(c)**3/q**3
    dy=dc/q-c*(g*dc).sum(1)[:,None]/q**2
    return y,np.linalg.norm(dy,axis=1)
txs=np.r_[0,np.pi/2,np.pi/4,.05,.2,.21,np.linspace(.01,3.1,20)]
# add the corners of f, where the error is largest
tt=np.linspace(0,np.pi/2,200001); y,_=curve(tt); v=np.abs(y[:,0]*y[:,1])-.2; txs=np.r_[txs,tt[:-1][v[:-1]*v[1:]<0]]
w=np.linspace(-1,1,60001)
for n in (1000,4000,16000,64000,256000):
    M=n//(2*k); M-=1-M%2; b=np.log(np.pi/2*M*2)
    z=np.linspace(0,.5,400001)**3*4; Q=np.exp(lQ(z,M)); Ga=2*((Q[1:]+Q[:-1])/2*np.diff(z)).sum(); e=0; mass=0
    for tx in txs:
        t=tx+np.sinh(b*w)/np.sinh(b)*np.pi/2; Y,sp=curve(t); x=curve(np.array([tx]))[0][0]
        nu=np.sign(Y)*np.abs(Y)**3; a=nu@x; aa=np.maximum(np.abs(a),1e-300)
        K=np.exp(2*n*np.log(aa)+lQ(np.linalg.norm(x-a[:,None]*Y,axis=1)/aa,M))*sp
        I=lambda v:((v[1:]+v[:-1])/2*np.diff(t)).sum()/Ga
        e=max(e,abs(I(f(Y)*K)-f(x))); mass=max(mass,abs(I(K)-1))
    print('n',n,'M',M,'error',round(e,7),'n*error',round(n*e,2),'n*|mass-1|',round(n*mass,2),flush=True)
