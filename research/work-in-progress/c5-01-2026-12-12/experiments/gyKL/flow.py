from hessian import *
def cof(w):
 n=len(w);V,b=bits(n)
 x=w@V
 # all deleted-row permanents at once
 u=np.vstack((np.ones(len(b)),x))
 y=np.cumprod(u[:-1],axis=0)*np.cumprod(np.vstack((u[:1],x[:0:-1])),axis=0)[::-1]
 c=(y*b)@(V-1).T
 return c/(np.sum(w*c)/n)
def path(w,show=False):
 n=len(w);C=cof(w);a=w*C;M=cof(a.T@a)
 L=np.log(C.clip(1.e-14))
 D=a-1/n
 F=(L@D.T);B=(D@M@D.T)
 t=np.diag(F).sum()
 s=np.diag(B).sum()
 z=(a@M@a.T)
 dp=(L-a@M)@a.T
 gap=np.diag(dp)[:,None]+np.diag(dp)[None,:]-dp-dp.T
 if show:print("a",np.round(a,3),"C",np.round(C,3),"M",np.round(M,3),"FM",np.round(F,3),np.round(B,3),round(t,4),round(s,4),round(t-s,4),"d",np.round(gap,3))
 I=(a*L).sum()+np.log(perm(w))
 # S(A)-H = -log C -log perW
 r=2*I-np.log(perm(a.T@a))-np.log(factorial(n)/n**n)
 return [t/max(s,1.e-10),t-s,gap.min(),np.linalg.eigvalsh((F+F.T)/2-B)[0],r,t,s]
if __name__=="__main__":
 g=np.random.default_rng(51)
 for n in range(2,10):
  v=[];best=100
  for i in range(750):
   w=rds(n,g)
   w=(1-1.e-4)*w+.0001/n
   r=path(w)
   if r[-1]<1.e-5:continue
   if r[0]<best:best=r[0];b=w
   v.append(r)
  print(n,np.min(v,0),np.max(v,0),flush=True)
  if best<1:
   print("w",np.round(b,4));path(b,True);np.save('flow'+str(n),b)
