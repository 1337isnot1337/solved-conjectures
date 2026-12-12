exec(open("ltest2.py").read().rsplit("for n,L",1)[0])
def prog3(L=70):
 i,j,d,A,b=data(3,7)
 levels=np.array([[t,u,v] for t in range(1,L+1) for u in range(6) for v in range(6) if 0<u+v<8],float)
 J=levels[:,i]*levels[:,j];J[:,d]=(J[:,d]-levels)*.5
 return i,j,d,sp.vstack((A,sp.csr_matrix(J))),np.r_[b,np.ones(len(J))]
def test3(a,alpha,beta,prog):
 H=np.array([[0,0,0],[0,0,1],[0,1,0]])
 x=np.array([a,1,alpha])/(a+1+alpha)
 v,M=test(prog,H,x,beta)
 return v,M
p=prog3(120)
best=-1
for a in [1,4,10,20,30,50]:
 for r in [.4,.5,.6,.636,.7,.707,.8,.9,1.]:
  v,M=test3(a,r,math.sqrt(2)-1,p)
  if v>best:
   best=v;print('new',a,r,v,np.round(M,5),flush=True)
