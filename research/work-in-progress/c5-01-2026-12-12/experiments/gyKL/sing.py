from test import *
def prob(a,depth=0):
 n=len(a);X,msk,v,h=mk(n);p=np.ones(1)
 for d,m in zip(a,msk):
  p=np.bincount(m.ravel(),(d[:,None]*p[None,:]).ravel())
 q=p**2/v;q/=q.sum()
 Y=(X==1)
 l=q@Y
 if not depth:return np.array([l.mean(),l.max(),l.min()])
 w=np.ones(n)
 num=np.zeros(n);temp=np.ones(n)
 for d in range(n-1):
  r=q@Y
  m=n-d;rj=np.argmax(np.where(w==1,r,-1))
  num[d]=r[rj]/(1.-1./m)**(m-1)
  w[rj]=0;q*=Y[:,rj];q/=q.sum()
 return num[:-1]
if __name__=='__main__':
 g=np.random.default_rng(847)
 for n in range(3,10):
  N=1000 if n<7 else 400 if n<9 else 110
  vals1=[];vals2=[]
  for j in range(N):
   a=rds(n,g);vals1.append(prob(a)/(1-1/n)**(n-1));vals2.append(prob(a,1))
  print(n,np.round(np.min(vals1,0),6),np.round(np.min(vals2,0),6),flush=True)
