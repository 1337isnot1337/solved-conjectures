from sqa import *
class SM:
 def __init__(self,case=6,cuts=[],levels=6,eq=True):
  self.f=f=Group(case)
  n=f.n
  self.W=np.eye(4*n).reshape(4,n,4*n)
  W=self.W
  w=W[:,0]
  self.total=tot=W.sum(axis=0)
  self.v=w
  self.score=score=np.array([sum(f.v(i,j)@W[j] for j in S) for i in S+[4]])
  self.s=s=score[:4].mean(axis=0)
  self.y=Y=np.array([[f.v(i,j)@tot for j in S] for i in S+[4]])
  limits=list(f.L)
  for i,j in B:
   if (case==6 or (i,j)==(0,2)):
    for u,v in [(2,2),(3,1),(1,3),(3,2),(2,3),(3,3)]:
     if u+v+1>levels:continue
     limits.append(f.one+(u*(u-1)/2)*f.h[i]+(v*(v-1)/2)*f.h[j]-u*v*f.v(i,j)-u*f.v(i,T)-v*f.v(j,T))
  for a in cuts:limits.append(a@np.eye(n)[:9])
  self.lines=ll=np.vstack([f.one,limits])
  extra=[]
  if eq:
   for i in range(3):extra.extend([score[i]-s,s-score[i]])
  for v in [np.full(4,.25),np.array([2,2,1.5,1.5])/7,np.array([1.5,1.5,2,2])/7]:
   extra+=[s-np.einsum('i,ijk,j->k',v,Y[:4],v)]
  mat=np.vstack([ll@W[i] for i in S]+[extra])
  self.hp=hpbuild([-tot[0],tot[0]]+list(-mat),[-1.,1.]+[0.]*len(mat),len(s))
 def go(self,alpha=0,beta=0,detail=False):
  v,x,d=optimize(self.hp,-self.score[-1]-alpha*self.s-beta*self.y[-1].sum(axis=0))
  if v is None:return None
  X=np.array(x)
  if detail:print('xy',np.round(self.total@X,4),np.round(self.v@X,4),'s',round(self.s@X,4), 'out',round(self.score[-1]@X,4))
  return -v
if __name__=='__main__':
 for case in [6,7]:
  q=SM(case)
  for a in [0,.25,.5,1.,1.5,2.,3.,5.]:
   val=q.go(a,0,True)
   print(case,a,val,(1+a)*t,flush=True)
