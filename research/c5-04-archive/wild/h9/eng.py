from block import *
from scipy.optimize import linprog
def projection(n,typ,detail=0):
 types,U,C,M,cost,v=moments(n)
 i=types.index(typ);t=(n-9)//3
 mu=U@v
 co=cost[i]
 cv=C[i]
 # optimize affine estimate of U using C as controls, with offset near centre
 # E of (U+b.C-a)^2
 rem=cv[t+1:,t+1:]+np.outer(U[t+1:],U[t+1:])
 bc=-np.linalg.solve(rem,((cv@v)[t+1:]+(mu-.25)*U[t+1:]))
 uu=U[t+1:];rr=(cv@v)[t+1:]
 vals=[]
 for a in np.linspace(.18,.34,81):
  b=-np.linalg.solve(rem,rr+(mu-a)*uu)
  z=v@cv@v+(mu-a)**2+(rr+(mu-a)*uu)@b
  # zero mass if q0=0
  # normalized Q = alpha*E1 + (1-alpha)*E0
  W=(X.mean(axis=1)-a)**2/z
  D=G[:,1]/co[1]
  # allow augmentations with flat vector
  anchors=X.sum(axis=1);l=anchors/84
  cap=np.column_stack([D,W,G[:,2]/co[2],G[:,3]/co[3]])
  sc=np.vstack([cap,[0,(43/84-a)**2/z,0,0]])
  y=linprog([0,0,0,0,-1],A_ub=np.column_stack([-sc,np.ones(len(sc))]),b_ub=np.zeros(len(sc)),A_eq=np.array([[1,1,1,1,0]]),b_eq=[1.],options={'threads':1})
  vals.append((-y.fun,a,z,y.x[:4],b))
 val,a,z,price,b=max(vals,key=lambda x:x[0])
 print('proj',n,typ,'UB',round(1/val,6),'a',round(a,4),'E',round(z,6),'price',np.round(price,4),flush=True)
 # equal-cost degree inflation if Ustar≥1 and U(Ystar complement)=t
 l,d=price[:2]
 for k in [0,2,4,6,8]:
  x=(28+k)/84
  e=18.666666666*(1-k/56)**2
  if detail: print(k,round(l*e/co[1]+d*(x-a)**2/z,5))
if __name__=='__main__':
 for p in sys.argv[1:]:
  n=int(p);typ=moments(n)[0]
  for T in [((n+1)//2,),next(i for i in typ if i[0]!=2),typ[0]]:projection(n,T,T==((n+1)//2,))
