import math, numpy as np
def metrics(A,U=(.5,.25,.1,.0625),limit=900):
 A=np.array(A,dtype=np.int64); d=len(A).bit_length()-1;n=len(A)
 split=[0.]*len(U); sumk=[0.]*len(U)
 zero=good=tot=av=0.
 mn=1e9
 for a in A:
    X=np.arange(a) if a<=limit else np.random.default_rng(int(a)).integers(0,a,limit)
    r=(X[:,None]*A[None,:])%a;r=np.minimum(r,a-r)
    vs=r&-r
    c=(r==0).sum(axis=1); ranks=c.bit_length() if False else np.floor(np.log2(c)).astype(int)+1
    nval=(int(a)//2).bit_length()
    cost=np.full((len(X),max(d,nval)),a*1.,dtype=float)
    for i in range(nval):cost[:,i]=np.where(vs==1<<i,r,a).min(axis=1)
    cost.sort(axis=1);cost/=a
    target=np.where(np.arange(len(cost[0]))[None,:]<=(d-ranks[:,None]),cost,0.)
    price=target.sum(axis=1)
    good+=np.mean((price<1)&(c<n))
    if np.any(c<n):mn=min(mn,np.min(price[c<n]))
    av+=np.minimum(2,price).mean()
    zero+=np.mean(c==1)
    for l,u in enumerate(U):
       depth=(cost<=u).sum(axis=1)
       split[l]+=np.mean(np.maximum(0,d+1-ranks-depth))
       sumk[l]+=np.mean(2.**(1-ranks-depth))*2*u
 print(n,A[:4],A[-1],round(good/n,3),round(mn,3),round(av/n,3),round(zero/n,3),'K',np.round(sumk,3),'D',np.round(np.array(split)/n,3),flush=True)
if __name__=='__main__':
 for k in (3,4,5,6,7):
    n=2**k
    for a in [range(1,n+1),range(1,2*n,2),range(n+1,3*n,2),range(n,2*n),np.arange(n)*1024+13,list(range(1,n,2))+list(range(n*128+1,129*n,2)),np.random.default_rng(272).choice(n*120,n,replace=False)+1]:
        metrics(a)
