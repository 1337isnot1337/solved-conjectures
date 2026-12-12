from vpress import *
initS=np.eye(4)
class Lift:
 def __init__(self,case,high,need,beta):
  f=VX(case,high,need);self.f=f
  self.beta=beta
  self.n=n=f.n
  self.ids=np.arange(4*n,dtype=np.int32)
  self.L=L=f.L
  self.A=A=sp.block_diag([-L]*4,format='csr')
  self.H=h=hp.Highs()
  for name,val in [('output_flag',False),('threads',1),('presolve','off'),('solver','simplex'),('dual_feasibility_tolerance',1e-8),('primal_feasibility_tolerance',1e-8)]:h.setOptionValue(name,val)
  h.addVars(4*n+1,np.r_[np.full(4*n,-hp.kHighsInf),0.],np.full(4*n+1,hp.kHighsInf))
  h.changeColCost(4*n,20.)
  h.addRows(A.shape[0],np.full(A.shape[0],-hp.kHighsInf),np.zeros(A.shape[0]),A.nnz,A.indptr,A.indices,A.data)
  h.addRow(1.,1.,4,np.arange(4)*n,[1.]*4)
  self.r=h.getNumRow()
  for k in range(7):h.addRow(-hp.kHighsInf,0.,1,[4*n],[-1.])
  e=f.R-t*np.eye(n)[0]
  y=e[:3]-e[3]
  self.lhs=np.concatenate((y,-y,e[3:4]))
  self.z=e[4:].sum(axis=0)+beta*e[3]
  self.maxdepth=0;self.ncall=0;self.nbad=0;self.path=[]
  self.old=np.full((7,4*n),np.nan)
  self.mix=None
 def hull(self,V):
  self.ncall+=1
  q=(V@self.lhs).reshape(7,-1)
  for i,j in zip(*np.where(q!=self.old)):
   self.H.changeCoeff(self.r+i,j,q[i,j])
  self.old=q
  c=(V@self.z).ravel()
  self.H.changeColsCost(len(c),self.ids,-c)
  self.H.run()
  if self.H.getModelStatus()!=hp.HighsModelStatus.kOptimal:
   self.H.clearSolver();self.H.run()
   if self.H.getModelStatus()!=hp.HighsModelStatus.kOptimal:raise RuntimeError(self.H.getModelStatus())
  self.sol=self.H.getSolution()
  self.mix=np.array(self.sol.col_value[:-1]).reshape(4,-1)
  val=-self.H.getObjectiveValue()
  return val
 def rec(self,V=initS,depth=0,method='long',limit=15000):
  if self.ncall>limit or self.nbad>3:return
  self.maxdepth=max(self.maxdepth,depth)
  val=self.hull(V)
  if self.ncall%2000==0:print('at',self.ncall,depth,self.maxdepth,self.nbad,flush=True)
  if val < -1e-6:
   self.path.append('p');return
  if depth>34:
   print('bad',np.round(self.mix[:,0]@V,5),round(val,7),flush=True)
   self.nbad+=1;return
  if method=='long':
   i,j=max(combinations(S,2),key=lambda p:sum((V[p[0]]-V[p[1]])**2))
  else:
   mix=self.mix[:,0]
   i,j=max(combinations(S,2),key=lambda p:(mix[p[0]]+.06)*(mix[p[1]]+.06)*sum((V[p[0]]-V[p[1]])**2))
  mid=(V[i]+V[j])/2
  self.path.append('abcdef'[B6.index((i,j))])
  for k in (i,j):
   W=V.copy();W[k]=mid
   self.rec(W,depth+1,method,limit)
B6=list(combinations(S,2))
if __name__=='__main__':
 for c,y,b in [(7,None,.90),(6,None,.40),(4,.51,-.45),(3,.51,0),(3,.56,-.45)]:
  for w in ([None] if c==4 else [(0,2,.93)] if c==6 else [(0,2,.93),(0,3,.93),(1,3,.93)]):
   L=Lift(c,y,w,b)
   print('start',c,y,w,b,flush=True)
   L.rec(method='weighted',limit=3000)
   print('ok',c,y,w,b,L.ncall,L.maxdepth,L.nbad,flush=True)
