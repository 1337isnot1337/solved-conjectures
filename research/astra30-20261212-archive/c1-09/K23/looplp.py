import pickle,time,sys
import numpy as np,scipy.sparse as sp
import warnings
warnings.filterwarnings('ignore')
import labels as l,loop as r
from scipy.optimize import linprog
def assemble():
 Z,Y=pickle.load(open('looptbl','rb'))
 A=l.mat(Y,len(Z));A.eliminate_zeros()
 b=np.zeros(A.shape[0]+1);b[-1]=1
 A=sp.vstack((A,sp.csr_matrix(np.ones((1,len(Z))))),format='csr')
 _,_,_,_,E,Q=pickle.load(open('labels.pkl','rb'))
 U=np.array([Q.index(l.unmark(tuple(z[r.ix(i,j)] for j in range(1,4) for i in range(j))))for z in Z])
 W=sp.csr_matrix((np.ones(len(Z)),(U,np.arange(len(Z)))),shape=(len(Q),len(Z)))
 return A,b,Z,W
def merge(aug):
 A,b,Z,W=assemble()
 if aug:
  F,d,n,V,E,Q=pickle.load(open('labels.pkl','rb'))
  if aug==1:
   F=F[F.shape[0]-1-1100*0:,:]
   # only K4 for this setting
  F=sp.hstack((F,sp.csr_matrix((F.shape[0],len(Z)))))
  A=sp.hstack((sp.csr_matrix((A.shape[0],n+E.shape[1])),A))
  P=sp.hstack((sp.csr_matrix((E.shape[0],n)),E,-W))
  A=sp.vstack((F,A,P));b=np.r_[d,b,np.zeros(P.shape[0])]
 return A,b,Z
def optimize(aug=0):
 A,b,Z=merge(aug)
 # maximizing unrooted rainbow book fraction
 R=np.array([sum(len({z[r.ix(i,j)]for i,j in r.combinations(range(4),2)if not (i==p and j==q)})==5 for p,q in r.combinations(range(4),2))for z in Z])/6
 M=np.array([sum(z[r.ix(i,i)]==z[r.ix(i,j)]for i,j in r.permutations(range(4),2))for z in Z])/12
 print('system',A.shape,A.nnz,'books',sum(R>0),flush=True)
 for u in [R,-R]:
  t=time.time()
  res=linprog(np.r_[np.zeros(A.shape[1]-len(Z)),u],A_eq=A,b_eq=b,method='highs-ipm',options={'threads':1,'time_limit':120})
  print('status',res.status,res.message[:88],round(time.time()-t,2),flush=True)
  if res.success:
   g=res.x[-len(Z):]
   print('vals',g@R,g@M,'n',sum(g>1.e-8),'r',max(abs(A@res.x-b)),flush=True)
   g.tofile('lp'+str(aug)+'.dat')
  else:break
if __name__=='__main__':
 optimize(int(sys.argv[1]))
