import contextlib,sys
with contextlib.redirect_stdout(None):from cycles import *
def matrix(cyc, select=None):
 if select is None:select=range(len(cyc))
 W=np.zeros((9,len(select)),int)
 blocks=[]
 for j,k in enumerate(select):
  W[:,j]=np.bincount(cyc[k],minlength=9)
  vals=np.unique(list(vars(cyc[k])),axis=0)
  U=np.zeros((len(vals),len(select)),int);U[:,j]=1
  blocks.append(np.c_[U,vals])
 return W,np.vstack(blocks).T
def testcyc(w,cycles):
 W,F=matrix(cycles)
 r=np.linalg.matrix_rank(W)
 print('size',W.shape,'rank',r,'routes',F.shape,flush=True)
 dct={}; cnt=0
 for B in I.combinations(range(len(cycles)),r):
  B=list(B)
  if np.abs(np.linalg.det(W[:,B]))<.1:continue
  d=np.linalg.solve(W[:,B],w)
  if np.min(d)<-1.e-6:continue
  u=np.zeros(W.shape[1]);u[B]=d.round(6)
  if u.tobytes() in dct:continue
  dct[u.tobytes()]=0; cnt+=1
  rr=linprog(np.r_[u,w],A_ub=-F.T,b_ub=np.zeros(F.shape[1]),bounds=(-1,1))
  if rr.fun< -1.e-5:
   print('bad',[(cycles[i],x) for i,x in enumerate(u) if x>0],'dual',rr.fun,rr.x.round(3))
   return
 print('no bad',cnt)
if __name__=='__main__':
 for w in ([3,3,2,3,3,2,0,2,2],[4]*6+[2]*3):
  for l in [2,3,4,5]:
   testcyc(np.array(w),[c for c in cycles if len(c)<=l])
