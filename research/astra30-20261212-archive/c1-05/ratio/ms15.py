exec(open("mgroup.py").read().split("for a in [.6775")[0])
def cert(lo,hi,tbl=True):
 m=(lo+hi)/2
 # permit rational choices normalized by max
 v0=np.ceil(200*2*q*hi-1.e-7)/200
 menu=[(u,v,w) for v in sorted(set([np.ceil(v0),v0])) for u in range(1,9) if mu*u+q*v<=lo+1e-8 for w in range(4,16)]
 if not menu:return -99,None
 u,v,w=np.array(menu).T[:,:,None]
 tests=[]
 for a in [lo,hi]:
  e=a-mu*u-q*v
  H=lambda y:mu*g(u*y)/u+q*g(v*y)/v+e*g(w*y)/w**2
  D=k*(2/m-a/m**2)-2*e/w**2; sig=.15
  y=np.linspace(0,1,151)[None,:]
  tests+=[D+(sig-k)*(2/m-a/m**2)+sig*H(1)-mu*(1-sig)/u,D+H(1)-r,D+sig*H(1)+np.min(H(y)-r*y,axis=1)[:,None]]
 C=np.hstack(tests)
 L=so.linprog([0.]*6+[1],np.c_[C,-np.ones(len(C))],np.zeros(len(C)),A_eq=np.array([[1]*6+[0]]),b_eq=[1],bounds=[(0,None)]*6+[(None,None)],options=dict(threads=1,parallel=False))
 return L.fun,[(int(j[0]),float(j[1]),int(j[2]),round(float(t),5)) for j,t in zip(menu,-L.ineqlin.marginals) if t>1e-6]
def solve(lo,hi):
 margin,ans=cert(lo,hi)
 if margin>.0006 or hi-lo<.03:
  print(round(lo,6),round(hi,6),round(margin,6),ans,flush=True)
 else: solve(lo,(lo+hi)/2);solve((lo+hi)/2,hi)
A=[.68,.86,.94,1.04,1.4,1.55,1.73,2,2.5,3.1,4,5,7]
for a,b in zip(A,A[1:]):solve(a,b)
