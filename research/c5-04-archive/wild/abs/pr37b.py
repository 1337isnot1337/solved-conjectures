from simple import *
from scipy import sparse
import warnings
warnings.filterwarnings('ignore')
def moment(q,v,n,m):
 a=n-q;w=comb(n,2)
 l=max(0,w-3*(n//2)*a+2*comb(a,2),q*max(0,q-(n+1)//2))
 r=min(comb(q,2),w-3*(n//2)*a+3*comb(a,2))
 G=min(9*v,12*v-3*max(l,v))
 low=max(v*(v-1)-9*v**2/(2*(q-1))-(q-6)*G/4,0)
 low=max(low,v*((comb(q-3,3)+comb(q-4,2))*v/comb(q,3)-comb(q-4,2)))
 high=min(v*(v+8)-9*v**2/q, v*((comb(q-3,3)-q+5)*v/comb(q,3)+q-5))
 d=comb(q-1,2)*comb(q-4,2)
 return low/d,high/d
def dual2(n,m):
 H,v,E,z,T=dual(n,m)
 K=H.shape[1]
 def ineq(w,c):
  nonlocal H,v
  H=np.vstack((H,w));v=np.r_[v,c]
 w=comb(n,2);k=n//2
 # ordered disjoint count
 low,high=moment(n,m,n,m)
 den=comb(n-1,2)*comb(n-4,2)
 # global G ≤12m-3w at all times
 ineq(-np.ones(K),-low*den*n)
 for h in sorted({a for a,b,r in T}):
  p=counts(n,m,h)
  ineq([-int(a==h)for a,b,r in T],-p*max(0,m-9*k+2))
 def eq(fn):
  nonlocal E,z
  E=np.vstack((E,[fn(a,b,r)for a,b,r in T]));z=np.r_[z,0]
 eq(lambda a,b,r: int(a==(0,1))-int(a==(1,0)))
 # Counts of a given root multiplicity within each first layer
 for h in sorted({a for a,b,r in T}):
  f=counts(n,m,h)
  u=3-h[0]-2*h[1]
  ineq([-int(a==h)*r for a,b,r in T],-f*u*max(0,k-9))
  ineq([-int(a==h)*int(b[0]) for a,b,r in T],-f*(1-h[0])*max(0,k-9))
  # disjoint high via point degree ≥ k
  ineq([int(a==h)for a,b,r in T],f*(m-3*k+8))
 # f(T) weighted disjointness forced by label 2-design
 # sum f(T)D(T) = m(W - 9k+9) - W
 eq(lambda a,b,r: 0)
 ftotal=(w-9*k+9)*m-w
 E[-1]=[int(a==(1,1))for a,b,r in T]
 z[-1]=ftotal
 return H,v,E,z,T
def eval37(n,m,e,mode=1,verbose=False):
 G=universal(n,m,n*(n-1)//6,n*(n-1)//2)
 first,loads,p1,p2=metrics(n,e)
 y=allrows(n,e)
 H,v,E,z,T=dual2(n,m)
 K=len(T)
 area=n*m*(m-1)
 p2=float(p2)*area
 ineq=[sparse.csr_matrix(H)]
 rhs=[v/area];eq=[sparse.csr_matrix(E)];eqr=[z/area]
 total=[];lens=[]
 for j,mass,pair in loads:
  q=3*(n//3-j)
  d=comb(q-1,2)
  ins=out=0
  for (_,r,i),row in first.items():
   cnt=counts(n,m,(r,i))
   ins+=cnt*row.get((j,1),0)*p1
   out+=cnt*row.get((j,0),0)*p1
  vals=[]
  for v0,(bot,top)in enumerate(G[q]):
   if bot>top:continue
   r1,r2=moment(q,v0,n,m)
   for h in range(0,j+1):
    vals.append([1,h,v0/d,h*(h-1),2*h*v0/d,r1,-r2,(top*1e-8 if h==0 else 0)])
  Z=np.asarray(vals).T;L=Z.shape[1]
  # append L cols
  for l in [eq,ineq]:
   for k in range(len(l)):l[k]=sparse.hstack((l[k],sparse.csr_matrix((l[k].shape[0],L))),format='csr')
  def add(X,Y):
   return sparse.hstack((sparse.csr_matrix(X),sparse.csr_matrix((len(X),sum(lens))),sparse.csr_matrix(Y)),format='csr')
  def plant(i):
   return -np.array([float(row.get((j,i),0))*p2 for row in y.values()])
  eq.append(add(np.vstack((np.zeros((3,K)),plant(2),plant(1))),Z[:5]))
  eqr.append(np.array([mass,ins,out,0,0],float))
  if mode:
   ineq.append(add(np.vstack((plant(0),-plant(0))),Z[5:7]))
   rhs.append([0.,0.])
  lens.append(L);total.append(Z[-1])
 A=sparse.vstack(ineq);B=sparse.vstack(eq)
 cost=-np.r_[np.zeros(K),*total]
 res=opt.linprog(cost,A_ub=A,b_ub=np.concatenate(rhs),A_eq=B,b_eq=np.concatenate(eqr),options={'threads':1})
 if not res.success:print(res.message);return
 p=G[0][m][0]/1e8
 if verbose:
  print('sizes',n,m,e,mode,B.shape,A.shape)
  i=K
  print('terms',*[round(np.dot(res.x[i+sum(lens[:k]):i+sum(lens[:k+1])],u),5)for k,u in enumerate(total)])
 print(n,m,e,mode,'P',p,'D',round(-res.fun,7),'budget',round(2*p+res.fun,7),flush=True)
if __name__=='__main__':
 for m in (530,666,400,600,270):
  for mode in (1,):
   eval37(37,m,3,mode,True)

