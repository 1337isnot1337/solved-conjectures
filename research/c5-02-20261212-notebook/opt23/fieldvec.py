from fieldlp import *
def vec(self):
 x,y=self.ij
 p=self.p;m=self.m;g=1-2*m/p
 q=.69
 a=(1-q*q)**.5
 cap=np.pi*a*(.5-m/p)+q-a*np.arcsin(q)
 for c in [0,.01,.03,.1,.2,1.]:
  for t in [-1,.04,.075,.1,.15,.2]:
   r=np.sqrt((self.z+c)/(g+c))*(2*(self.z>t)-1)
   v=r[x]*r[y]
   self.U.append(np.stack([v*0,v*0,cap+v,cap-v]).ravel())
def ext(self):
 q=self.n;p=self.p
 z=self.z
 # PSD constraints on z-weighted law to come
def scores(self,x):
 U=self.U
 Y=np.stack(U)
 v=self.F@x
 for i in [None,0,1,2,3,4]:
  u=Y if i==None else Y[:-36]
  obj=np.ones(Y.shape[1])
  if i!=None:obj=Y[-36+i]
  r=linprog(obj,A_ub=-u,b_ub=np.zeros(len(u)),A_eq=self.B,b_eq=v,bounds=(0,None),method='highs-ds',options={'threads':1,'primal_feasibility_tolerance':1.e-9})
  if r.success:print(i,r.fun,flush=True)
  else:print(i,r.message[:95])
if __name__=='__main__':
 n=17
 q=Test(.29,n);vec(q)
 for f in sys.argv[1:]:
  x=np.load(f)[:D];note(f)
  q.sep(x)
  scores(q,x)
