from full import *
print('q',q,'rels',len(rels),'families',len(fam),flush=True)
cols=[];desc=[]
def add(i,v):
 t=fam[i][2]
 cols.append(np.einsum('kij,i,j->k',t,v,v));desc.append((i,v))
for i,(_,c,_) in enumerate(fam): add(i,np.ones(len(c)))
for round in range(501):
 mat=np.stack(cols)
 ret=so.linprog(np.r_[np.ones(q),np.zeros(len(rels))],A_ub=mat*np.r_[-np.ones(q),np.ones(len(rels))],b_ub=np.zeros(len(cols)),A_eq=np.array([[0]*q+[1]*len(rels)]),b_eq=[1],method='highs',options={'threads':1,'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
 h=ret.x; new=0; up=0
 for i,(_,c,t) in enumerate(fam):
  a=np.einsum('i,ijk->jk',h*np.r_[-np.ones(q),np.ones(len(rels))],t)
  val,vec=np.linalg.eigh(a)
  if val[-1]>1e-8:
   add(i,abs(vec[:,-1]));new+=1
  up=max(up,val[-1])
 if round%25==0:print(round,ret.fun,up,len(cols),flush=True)
 if not new or up<1.e-7 or ret.fun>.38 and q>=7:break
print('bounds',ret.fun,ret.fun+q*up)
print('dual',[(a,round1) for a,b in zip(range(1,q+1),h) if (round1:=float('%.4f'%b))])
print('support',[(r,float('%.4f'%v)) for r,v in zip(rels,h[q:]) if v>1e-4])
y=-ret.ineqlin.marginals
print('costs',np.round(mat.T[:q]@y,5))
import pickle
pickle.dump((fam,rels,desc,y),open('fg%d.%d'%(q,dmax),'wb'))
