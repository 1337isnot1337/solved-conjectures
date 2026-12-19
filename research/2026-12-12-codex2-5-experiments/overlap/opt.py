from decimal import Decimal as num,getcontext
import sys
getcontext().prec=88
def init(a,b,c,K):
 A=num(a)/c; B=num(b)/c
 H,X,T,Y=([num(1)] for _ in range(4))
 l,u,r=([num(0)] for _ in range(3))
 for k in range(1,K+1):
    T.append(sum(X[s]*T[k-s-1] for s in range(k)))
    r.append(sum(H[s]*T[k-1-s] for s in range(k)))
    v=sum(l[s]*X[k-s] for s in range(1,k))
    X.append((A*v+B*r[k]+sum(u[s]*H[k-s] for s in range(1,k)))/(k*(k+1+A)))
    H.append((k+1)*X[k])
    l.append(k*X[k]-v)
    u.append(B*r[k]-A*l[k])
    Y.append(b*sum(r[s]*Y[k-s] for s in range(1,k+1))/k)
 return u,Y,l
def grid(a,b,c,K,N,save=False):
 d=a+c
 u,Y,l=init(a,b,c,K)
 YS=[Y]
 JS=[[] for j in range(c)]
 for n in range(1,N+1):
    for j in reversed(range(c)):
        Z=[num(1)]
        for k in range(1,K+1):
            Z.append(((d*n-j)*Y[k]+j*sum(u[s]*Z[k-s] for s in range(1,k+1)))/(d*n-j+k))
        Y=Z
        if save:JS[j].append(Y)
    YS.append(Y)
 return YS,JS
def fail(T):
 Z=[r[1:]for r in T]
 for d in range(len(T)):
    if min(min(r)for r in Z)<-num('1e-43'):
        for n,r in enumerate(Z):
            if min(r)<-num('1e-43'):
                k,v=next((k+1,v)for k,v in enumerate(r)if v<-num('1e-43'))
                return n,d,k,float(v)
    Z=[[x-y for x,y in zip(r,s)]for r,s in zip(Z,Z[1:])]
 return 'ok'
if __name__=='__main__':
 K,N=map(int,sys.argv[1:3])
 for a,b,c in [(1,1,3),(1,1,4),(1,1,8),(1,1,2),(1,2,3),(2,1,3),(1,5,4),(7,1,4),(2,2,9),(10,4,6),(3,20,3),(6,12,17),(1,1,33),(21,1,2),(10,40,70)]:
    Y,J=grid(a,b,c,K,N,True)
    print((a,b,c),fail(Y),fail(Y[1:]),fail(J[-1]),min(float(s)for s in init(a,b,c,K)[0][1:]),flush=True)
