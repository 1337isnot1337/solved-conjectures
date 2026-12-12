from labels import *
import pickle,warnings
warnings.filterwarnings('ignore')
def run(data,goal=None,tag='feas',limit=40):
 A,b,n,V,E,Q=data
 nb=A.shape[1]
 val=np.zeros(nb) if goal is None else goal
 C1=None;rhs=None;Y=[];start=time()
 for k in range(limit):
  res=linprog(val,A_ub=C1,b_ub=rhs,A_eq=A,b_eq=b,method='highs-ipm',options={'threads':1,'time_limit':45,'ipm_optimality_tolerance':1.e-9,'primal_feasibility_tolerance':1.e-8,'dual_feasibility_tolerance':1.e-8})
  if not res.success:
   print(tag,'iteration',k,'status',res.status,res.message[:110],'t',round(time()-start,2),flush=True);return
  x=res.x;x.tofile(tag+'.primal');res.eqlin.marginals.tofile(tag+'.dual')
  loss=[];masses=[];cuts=[]
  for u,(name,h,T,D) in enumerate(V):
   R=(D@x[:n]).reshape(len(T),len(T))
   a,U=np.linalg.eigh(R);sel=a<-1.e-8
   masses.append(R.sum());loss.append(a[0])
   if sel.any():
    W=U[:,sel].T
    B=(W[:,:,None]*W[:,None,:]).reshape(len(W),-1)
    cuts.append(-sp.csr_matrix(B)@D)
    Y.extend((u,w) for w in W)
  if k<4 or k%5==0 or not cuts:
   print(tag,k,'obj',round(res.fun,7),'mass',np.round(masses,4),'err',round(min(loss),8),'t',round(time()-start,2),'cuts',len(Y),flush=True)
  if not cuts:break
  S=sp.vstack(cuts,format='csr')
  L=sp.hstack([S,sp.csr_matrix((S.shape[0],nb-n))])
  C1=sp.vstack([C1,L])if C1 is not None else L
  rhs=np.zeros(C1.shape[0]);pickle.dump(Y,open(tag+'.cuts','wb'))
if __name__=='__main__':
 data=pickle.load(open('labels.pkl','rb'))
 run(data)

