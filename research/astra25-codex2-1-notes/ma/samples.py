import numpy as np
from numpy import linalg as la

def koebe_evolve(seq,n):
    # Coefficients of the disk self-map divided by its derivative, in ascending order.
    U=np.zeros(n+1,dtype=complex);U[0]=1
    s=1
    for t,angle in seq:
        l=s*np.exp(1j*angle)
        # s K_l(U), expressed as V/(1-lt z V)^2 = U/(1-l z U)^2
        # V = U+2l(1-t) z UV-l^2 z^2 UV(U-t^2 V)
        V=np.zeros_like(U);V[0]=1
        W=np.zeros_like(U);W[0]=1
        for j in range(1,n+1):
            a=W[:j-1]@(U[j-2::-1]-t*t*V[j-2::-1]) if j>1 else 0
            V[j]=U[j]+2*l*(1-t)*W[j-1]-l*l*a
            W[j]=V[:j+1]@U[j::-1]
        s*=t;U=V
    return U

def matrices(seq,m=16):
    U=koebe_evolve(seq,2*m)
    c=np.zeros_like(U);c[0]=1
    for i in range(1,2*m+1): c[i]=(U[i]-c[1:i]@c[i-1:0:-1])/2
    to=np.tri(m,dtype=bool);p,q=np.indices(to.shape)
    C=c[p-q]*to
    A=np.cumsum(abs(c[:m])**2)
    B=np.zeros_like(U);B[0]=1
    for i in range(1,2*m+1): B[i]=-B[:i]@U[i:0:-1]
    D=C@B[p+q+2]@C.T
    X=U[p+1]*U[q+1]-U[p+q+2]
    assert np.max(abs(C@D@C.T-X))<2e-6*m*m
    return U,c,A,B,D,X
def scores(seq,m=16):
    U,c,A,B,D,X=matrices(seq,m)
    ix=np.arange(1,m+1)
    M=np.outer(ix,ix)
    ST=np.outer(A,A)/M
    dif=D-np.outer(c[1:m+1],c[1:m+1])
    F=np.cumsum(np.cumsum(abs(D)**2,0),1)/M
    Y=(np.cumsum(np.cumsum(abs(dif)**2,0),1)+np.add.outer(np.cumsum(abs(c[1:m+1])**2),np.cumsum(abs(c[1:m+1])**2)))/np.add.outer(ix,ix)
    vals=[F,F*ST,Y,abs(X)/M]
    return [(float(v.max()),np.unravel_index(v.argmax(),v.shape))for v in vals]
if __name__=='__main__':
    for t,a in [(.6,.01),(.6,.7),(.1,.2),(.9,.5),(.999,.7),(.5,3.14)]:
        print(t,a,scores([(t,0),(0,a)]))
    best=[(0,None) for _ in range(4)]
    rng=np.random.default_rng(26526)
    for i in range(2000):
        n=rng.integers(2,6)
        a=rng.uniform(-1,1,size=n)*10**rng.uniform(-2,.5)
        s=rng.uniform(0,1,size=n);s.sort();s=s[::-1];s[-1]=0
        seq=list(zip(s/np.r_[1,s[:-1]],a))
        for p,(x,z) in enumerate(scores(seq,20)):
            if x>best[p][0]:best[p]=(x,z,seq)
    print(*best,sep='\n')
