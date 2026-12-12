from setup7 import *
from pr37b import cm,counts,dual2,moment, sparse, opt, np
from collections import defaultdict
def complete(g,u):
 if g>u or (u-g)%2:return 0
 return perm(u,g)*df(u-g)
@cache
def sides(n,r,s):
 t=(n-r)//3
 cells,sigs=cm.signatures(s)
 ret={}
 for sig,ends in sigs:
  groups=[1<<i for i in range(s+1)]
  for c,(a,b) in zip(sig,cells):
   if c and a!=b:
    groups[a]|=groups[b]
    y=groups[a]
    for i,z in enumerate(groups):
     if z&y:groups[i]=y
  join={k:sum(e for g,e in zip(groups,ends)if g==k)for k in set(groups)}
  num=complete(sum(ends),n-3*s)
  row=defaultdict(float)
  for j in range(3,t+1):
   for mask in range(j%2,2**(s+1),2):
    i=mask.bit_count()-j%2
    if j-i>t-s or any(k&mask and k&mask!=k for k in join):continue
    ins=tuple(sorted(v for k,v in join.items()if k&mask))
    a=comb(t-s,j-i)*cm.connected(j-i,ins,True)
    b=complete(sum(ends)-sum(ins),n-3*s-3*(j-i))
    row[j,i]+=a*b/num
  ret[sig]=row
 return ret
def probe(n,m,r=7,dups=0,loss=None,mode=1,verbose=True):
 t=(n-r)//3
 short,Zcap,base1=make(n,r,m,dups,loss)
 bg=next(iter(sides(n,r,0).values()))
 loads=[(j,n*bg[j,0],None)for j in range(3,t+1)]
 first=sides(n,r,1)
 y=sides(n,r,2)
 p1=t/comb(n,3);p2=p1*(t-1)/comb(n-3,3)
 H,v,E,z,T=dual2(n,m)
 K=len(T)
 area=n*m*(m-1)
 p2=float(p2)*area
 ineq=[sparse.csr_matrix(H)]
 rhs=[v/area];eq=[sparse.csr_matrix(E)];eqr=[z/area]
 total=[];lens=[]
 for j,mass,pair in loads:
  q=n-3*j
  d=comb(q,3)/(t-j) if t>j else float('inf')
  ins=out=0
  for (_,r,i),row in first.items():
   cnt=counts(n,m,(r,i))
   ins+=cnt*row.get((j,1),0)*p1
   out+=cnt*row.get((j,0),0)*p1
  vals=[]
  for v0,top in (Zcap if mode!=2 else base1)[q].items():
   r1,r2=moment(q,v0,n,m)
   fac=max(0,(t-j)*(t-j-1))/((q/3)*(q/3-1))
   r1*=fac;r2*=fac
   for h in range(0,j+1):
    vals.append([1,h,v0/d,h*(h-1),2*h*v0/d,r1,-r2,(top if h==0 else 0)])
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
 if verbose:
  print('duals',[(i,round(float(-v),8))for i,v in enumerate(res.ineqlin.marginals[:len(H)])if abs(v)>1e-10])
  print('eq',[(i,round(float(-v),8))for i,v in enumerate(res.eqlin.marginals[:len(E)])if abs(v)>1e-10])
  print('joint',-res.eqlin.marginals[len(E):].reshape(-1,5))
  print('ex',-res.ineqlin.marginals[len(H):].reshape(-1,2))
  print('terms',*[round(np.dot(res.x[K+sum(lens[:k]):K+sum(lens[:k+1])],u),6)for k,u in enumerate(total)])
  print(n,m,r,mode,'short',short,'long',-res.fun,'pass',short+res.fun,flush=True)
 return short+res.fun
if __name__=='__main__':
 for arg in sys.argv[1:]:
  a,b=map(int,arg.split(','))
  for mode in (2,):probe(a,b,mode=mode)

