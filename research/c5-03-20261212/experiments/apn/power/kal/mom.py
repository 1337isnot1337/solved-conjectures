import numpy as np
from collections import Counter
def data(m):
 q=2**m; n=q-1
 for p in range(q+1,2*q,2):
  alpha=[1]
  for j in range(1,n):
   t=alpha[-1]<<1
   alpha.append(t^p if t>=q else t)
  if len(set(alpha))==n: break
 a=np.array(alpha,dtype=int)
 lg=np.zeros(q,dtype=int); lg[a]=np.arange(n)
 def mul(x,y):
  return a[(lg[x]+lg[y])%n]*((x!=0)&(y!=0))
 z=np.arange(q)
 tr=np.zeros(q,dtype=int); e2=tr.copy();v=z.copy()
 for i in range(m):
  e2 ^=mul(tr,v)
  tr ^=v
  v=mul(v,v)
 assert max(tr)==max(e2)==1
 psi=1-2*tr
 gam=1j**tr*(1-2*e2)
 def fwht(D):
  D=D.copy()
  for t in range(m):
   d=D.reshape(q>>(t+1),2,1<<t,n)
   u=d[:,0].copy()
   d[:,0]+=d[:,1]
   d[:,1]=u-d[:,1]
  return D
 def ft(D):
  return np.fft.fft(fwht(gam[:,None]*D),axis=1)
 def inv(D):
  m=gam.conj()[:,None]*fwht(np.fft.ifft(D,axis=1))/q
  err=abs(m-m.real.round()).max()
  if err>0.01: print('err',err)
  return m.real.round().astype('i8')
 B=np.zeros((q,n))
 B[a,np.arange(n)]=1
 C=np.tile(psi[a],(q,1))
 X=ft(B);Y=ft(C)
 kl=np.fft.ifft(np.fft.fft(psi[a])**2).real.round().astype('i8')
 def dist(g):
  D=inv(g)[a^1]
  H=np.take_along_axis(D,(np.arange(n)[None,:]+np.arange(n)[:,None])%n,axis=1)
  E=(H*psi[a,None]).reshape(n//3,3,n).sum(axis=0)
  A=E[0]-E[2];R=E[1]-E[2]
  return A,R,E.sum(axis=0)
 return locals()
def step(m):
 d=data(m)
 a,q,n,kl,X,Y,psi,dist=[d[k] for k in ['a','q','n','kl','X','Y','psi','dist']]
 G=(-1)**(m//2+1)*(2**(m//2))
 for name,g in [('B5',X**5),('B3C',X**3*Y),('BC2',X*Y**2),('A',X**5-5*X**3*Y+5*X*Y**2)]:
  A,R,S=dist(g)
  assert (A@kl+0)==A@kl
  assert not R@kl
  print(m,name,'G',G,'range',min(A),max(A),'gcd',np.gcd.reduce(A),'KL', A@kl, 'K3', A@(kl**3-3*q*kl), 'tot',A.sum(), 'uni',len(set(A)),'tot0',S.sum(),flush=True)
  if name=='A':
   np.savetxt(str(m)+'.tsv',np.column_stack([np.arange(n),a,psi[a],kl,A,R,S]),fmt='%d',delimiter='\t')
if __name__=="__main__":
 for m in range(2,11,2):step(m)
