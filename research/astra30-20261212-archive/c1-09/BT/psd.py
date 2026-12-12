from edge_model import *
from time import time
def moments(T,M,u):
 I=len(T);J=len(M);N=I+J
 r=[];k=[];v=[]
 def place(i,j):
  s=(i+1)*(I+1)+(j+1)
  r.append(s);k.append(max(i,j));v.append(1.)
 for i in range(I):
  place(-1,i);place(i,-1)
  r.append((i+1)*(I+2));k.append(i);v.append(u)
 for l,(i,j,c)in enumerate(M):
  for a,b in [(i,j),(j,i)]:
   r.append((a+1)*(I+1)+(b+1));k.append(I+l);v.append(1.)
 return sp.csr_matrix((v,(r,k)),shape=((I+1)**2,N))
def psd(F,G,h,u,sign=1,maxit=30,show=False,fun=None):
 T,M,A,b,c=matrixLP(F,G,h,u)
 V=moments(T,M,u)
 C=None;d=None;start=time();W=[]
 if fun is not None:c=fun(T,M,c)
 for it in range(maxit):
  res=linprog(c*sign,A_eq=A,b_eq=b,A_ub=C,b_ub=d,method='highs-ipm',options={'threads':1,'presolve':True,'time_limit':8})
  if not res.success:
   return res.status,it,None
  R=(V@res.x).reshape(len(T)+1,-1);R[0,0]=1
  alpha,U=np.linalg.eigh(R)
  sel=alpha<-3e-7
  if show and (it<5 or it%10==0):
   print('it',it,'obj',-c@res.x,'a',alpha[0],'nnz',(res.x[:len(T)]>1e-8).sum(),'t',round(time()-start,1),flush=True)
  if not sel.any():return 0,it,(-c@res.x,res.x[:len(T)],R,T)
  Y=U[:,sel].T
  Z=-sp.csr_matrix((Y[:,:,None]*Y[:,None,:]).reshape(len(Y),-1))@V
  C=Z if C is None else sp.vstack([C,Z])
  d=Y[:,0]**2 if d is None else np.r_[d,Y[:,0]**2]
 return -1,maxit,(-c@res.x,res.x[:len(T)],R,T)
def run():
 F=list(orbits())[7][0]
 for row in open('edge.log'):
  if row.startswith('F '):
   if ' h 0' in row:break
   continue
  e=row.split()
  if float(e[3])<0:continue
  G=tuple(sum(1<<int(x) for x in y) for y in e[4:])
  print('G',*map(digits,G),flush=True)
  for s in (1,-1):
   status,i,q=psd(F,G,5,1./104,s,24,True)
   print('res',status,i,q[0]if q else None,flush=True)
   if status==2:break
if __name__=='__main__':run()
