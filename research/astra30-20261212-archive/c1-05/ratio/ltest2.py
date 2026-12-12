exec(open('localtest.py').read().split('for n,L')[0])
warnings.filterwarnings('ignore')
def quadmax(B):
 r=len(B);best=0;vec=None
 for t in range(2,r+1):
  ids=np.array(list(itertools.combinations(range(r),t)),int)
  C=B[ids[:,:,None],ids[:,None,:]]
  M=np.block([[C,-np.ones((len(C),t,1))],[np.ones((len(C),1,t)),np.zeros((len(C),1,1))]])
  a=np.zeros((len(C),t+1,1));a[:,-1]=1
  try:ans=np.linalg.solve(M,a).reshape(len(C),t+1)
  except: ans=np.einsum('ijk,ik->ij',np.linalg.pinv(M),a[:,:,0])
  score=ans[:,-1]*(np.min(ans[:,:-1],axis=1)>-1e-7)
  idx=np.argmax(score)
  if score[idx]>best:
   best=score[idx];vec=np.zeros(r);vec[ids[idx]]=ans[idx,:-1]
 return best,vec
def test(prog,H,x,c=2**.5-1,fraction=1):
 i,j,d,A,b=prog
 a=x[i]*x[j]; a[d]*=.5
 h=H[i,j]
 v=a*(1+2*c*h)
 bounds=[(-20,0 if u else 1) if not w else (.5,1) for u,w in zip(d,h)]
 for step in range(60):
  res=so.linprog(-v,A_ub=A,b_ub=b,bounds=bounds,method='highs',options={'threads':1,'parallel':False})
  if not res.success:return -100,None
  val=-res.fun-c*(a@h);mat=np.zeros_like(H,dtype=float);mat[i,j]=mat[j,i]=res.x
  if val<1e-7:break
  mx,z=quadmax(mat)
  if mx<2e-7:break
  row=z[i]*z[j];row[d]*=.5
  A=sp.vstack((A,sp.csr_matrix(row)));b=np.r_[b,0.]
 return val,mat
for n,L in ((3,12),(4,10),(5,8),(6,6)):
 print('start',n,L,flush=True);prob=data(n,L);best=-10
 for g in nx.graph_atlas_g():
  if len(g)!=n or not g.number_of_edges() or max(nx.triangles(g).values())>0: continue
  v,(x,M)=check(prob,g,35)
  if v>best:best=v
  if v>1e-6:
   print('possible',n,v,g.edges(),np.round(x,4),np.round(M,4),flush=True)
   if v>.003:break
 print('end',best,flush=True)
