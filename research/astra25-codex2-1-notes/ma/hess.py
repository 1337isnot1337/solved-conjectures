import numpy as np, sys
from numpy import linalg as la
# epsilon-adic coefficient y ≡ y0 + i*t*y1 - t^2*y2.
# For each control, chain rotation derivative magnitudes exact to degree 2.
def jets(u,s,k):
    L=u.shape[1]; n=2*k
    # Use Koebe first variation via Legendre polynomial. second via cross-derivative.
    # U_n(theta)= sum_j ...; fixed slit time u piece integrate exactly using quadrature if matrix small.
def vel(s,k):
    # y=K, Q=(1+4s K)^(-1/2), R_n= [z^n] 2 K^2 Q
    # H_n=[z^n] d_y(2y^2 Q)=(3+Q^2)yQ
    # Z_n=[z^n] K^2 Q^2
    s=np.array(s)
    x=1-2*s
    P=np.zeros((len(s),k+1));U=P.copy()
    P[:,0]=1;P[:,1]=x;U[:,0]=1;U[:,1]=2*x
    for n in range(2,k+1):
        P[:,n]=((2*n-1)*x*P[:,n-1]-(n-1)*P[:,n-2])/n
        U[:,n]=2*x*U[:,n-1]-U[:,n-2]
    R=P*0
    R[:,2:]=2*P[:,:-2].cumsum(1).cumsum(1).cumsum(1)
    Z=P*0
    Z[:,2:]=U[:,:-2].cumsum(1).cumsum(1)
    H=P*0
    H[:,1:]=3*P[:,:-1].cumsum(1)
    # y Q^3 = z(1-z)/(1-2 x z+z^2)^(3/2)
    deriv=P*0
    for n in range(1,k+1):
        deriv[:,n]=(2*n-1)*P[:,n-1]+(deriv[:,n-2]if n>1 else 0)
    H+=deriv;H[:,1:]-=deriv[:,:-1]
    return R,H,Z
def qdata(s,k,p=None):
    if not p:p=k
    nodes,w=np.polynomial.legendre.leggauss(p)
    a=(nodes+1)/2;w=w/2;L=len(s)-1;ds=np.diff(s)
    q=(s[:-1,None]+ds[:,None]*a).flatten();R,H,Z=vel(q,k)
    int_q=lambda B:np.einsum('irj,r,i->ij',B.reshape(L,p,k+1),w,ds)
    l=int_q(R); ZZ=int_q(Z);h=int_q(H)
    # cross when two variations on same interval, time t in [s(v), s(v+1)], r in [s(v),t]
    qt=(s[:-1,None,None]+ds[:,None,None]*np.outer(a,a)).flatten()
    _,Hq,_=vel(qt,k)
    inner=np.einsum('iruj,u,r,i->irj',Hq.reshape(L,p,p,k+1),w,a,ds)
    # quadratic form M (with eps expansion minus)
    M=np.zeros((k+1,L,L))
    for n in range(2,k+1):
        J=np.triu(h[:,1:n]@l[:,n-1:0:-1].T,1)
        diag=ZZ[:,n]+np.einsum('irj,irj,i,r->i',inner[:,:,1:n],R.reshape(L,p,k+1)[:,:,n-1:0:-1],ds,w)
        M[n]=np.diag(diag)+(J+J.T)/2
    assert max(abs(l.sum(0)-np.arange(k+1)*np.arange(-1,k)))<1e-5
    assert max(abs(M.sum((1,2))-np.arange(k+1)*np.arange(-1,k)**2/2))<1e-4
    return l.T,M
def derivMa(n,m,l,M):
    N=n+m-1;v=m*l[n]+n*l[m]-l[N]
    return (m*M[n]+n*M[m]-M[N]+(np.outer(l[n],l[m])+np.outer(l[m],l[n]))/2-np.outer(v,v)/(2*(n-1)*(m-1)))
if __name__=='__main__':
    K=int(sys.argv[1]);d=int(sys.argv[2])
    s=(1-np.cos(np.linspace(0,np.pi,d+1)))/2
    x,y=qdata(s,2*K,12)
    out=[]
    for n in range(2,K+1):
        for m in range(n+1,K+1):
            w=derivMa(n,m,x,y)/np.sqrt(np.outer(np.diff(s),np.diff(s)))
            ev=la.eigvalsh(w)
            out.append((ev[1]/(n*m),n,m,ev[0]))
    print(sorted(out)[:11])
    np.savez(f'control{K}.{d}',s=s,x=x,y=y)
