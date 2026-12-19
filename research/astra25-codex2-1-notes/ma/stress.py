import numpy as np,sys
from numpy import linalg as la
def op(a,b):return (np.outer(a,b)+np.outer(b,a))/2
def linear(a):return np.diff(a,axis=0,prepend=np.zeros_like(a[:1]))
def bilinear(a):return linear(linear(a.transpose(1,0,*range(2,len(a.shape)))).transpose(1,0,*range(2,len(a.shape))))
def calc(x,y,K):
    U=x[1:]
    c=linear(U)/2
    m=linear(y[1:]-np.array([c[:i+1].T@c[i::-1] for i in range(len(c))]))/2
    a=np.arange(K+1)
    X=np.array([[((j+1)*U[i]+(i+1)*U[j]-U[i+j])for j in a]for i in a])
    Y=np.array([[((j+1)*y[i+1]+(i+1)*y[j+1]-y[i+j+1]+op(U[i],U[j]))for j in a]for i in a])
    xx=bilinear(X)
    yy=bilinear(Y)
    C=c[:K].copy();b=m[:K].copy()
    P=(np.cumsum(np.einsum('ni,nj->nij',C,C)-2*b,axis=0))
    D1=xx[1:,1:]-C[:,None]-C[None,:]
    # D1 convolution with linear(c) in one variable, symmetric
    d=linear(C)
    S=np.zeros((K,K,len(C[0]),len(C[0])))
    for i in range(K):
        S[i]=np.einsum('rj,bri->bij',d[:i+1],D1[i::-1].transpose(1,0,2))
    S=S+S.transpose(1,0,2,3)
    D2=yy[1:,1:]-b[:,None]-b[None,:]-(np.einsum('ij,kl->ikjl',C,C)+np.einsum('ij,kl->iklj',C,C)+S+S.transpose(0,1,3,2))/2
    # at constant rotation, D_ij =e^(i*(i+j)theta)
    I=np.add.outer(a[1:],a[1:])
    print('errors',np.abs(D1.sum(2)-I).max(),np.abs(D2.sum((2,3))-I**2/2).max(),np.abs(P.sum((1,2))).max(),flush=True)
    F=np.einsum('abi,abj->abij',D1,D1)-2*D2
    F=F.cumsum(0).cumsum(1)
    for i in range(K):
        for j in range(i,K):
            A=i+1;B=j+1
            h=D1[:A,:B]
            V=h-h.mean(1,keepdims=True)-h.mean(0,keepdims=True)+h.mean((0,1),keepdims=True)
            p=P[i]/A+P[j]/B
            Z=F[i,j]/(A*B)
            W=Z-np.einsum('abi,abj->ij',V,V)/(A*B)
            yield A,B,Z,Z+p,W,W+p
if __name__=='__main__':
    t=np.load(sys.argv[1]); s=t["s"];K=int(sys.argv[2])
    ds=np.diff(s);ds2=np.sqrt(np.outer(ds,ds))
    worst=[[]for _ in range(4)]
    for i,j,*mats in calc(t["x"],t["y"],K):
        ev=[la.eigvalsh(M/ds2)[-1] for M in mats]
        for a,L in zip(ev,worst):
            if a>1e-6:L.append((a,i,j))
        if i<=7 and (ev[3]>1e-6 or (i==j or j==i+1)):print(i,j,*np.round(ev,5))
    for L in worst:print('total',len(L),sum(i<j for x,i,j in L),sorted(L,reverse=True)[:7])
