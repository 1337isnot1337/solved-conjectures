from svaopt import *
from diagnew import dupper,vect

def priced(path,delta):
 for t,z,w in parse(path):
  c=z*1e-14
  M={k:(h*1e-14,*[1.e-14*((579-u)*(2*h-z)+v+(1-1/u)*min(l0,l1+741*delta*h,l2+741*delta*(2*h-z)))for u in (1,2,3)]) for k,(h,v,l0,l1,l2)in w.items()}
  yield t,c,M
@cache
def stat(p,x):
 m=0;S=[0]+[j for j in range(1,40)if x>>j&1]
 ed=[]
 for i,k in enumerate(p):
  ed.extend([(m+j,m+j+1 if j%2==0 else m+(j+1)%(2*k))for j in range(2*k)])
  m+=2*k
 cols=[];out=[]
 for r in [0,1]:
  E=[a for a in ed[r::2]if a[0]in S and a[1]in S]
  h=int(len(E)>0)
  k=2*int(any(0 in e for e in E))+int(any(0 not in e for e in E))
  idx=-1
  if h:
   e=E[0];idx=next(z for z in S[1:]if (z in e)==(0 in e))
  cols.append((k,idx))
  out.append({b if a in S else a for a,b in ed[r::2]if (a in S)!=(b in S)})
 return (cols[0][0]*4+cols[1][0],int(cols[0][1]>0 and cols[0][1]==cols[1][1]),len(out[0]&out[1]))
def target(g):
 z=np.array([33+g,3-g,3-g,g],float)
 return np.r_[(np.outer(z,z)-np.diag(z)).ravel(),2*(3-g),12*36]/(39*38)
def table(file,part,mix,delta,rho,bon=True,a=.57,show=0,profile=1,beta=0):
 N=comb(39,3);W=comb(39,2);M=39*38
 h=W*vect(delta,rho)
 A=[];B=[];C=[];D=[];U=[];obj=0.;names=[]
 for i in range(len(part)):
  p=part[i];z,w=file[p];x=mix[i]
  if x<1e-10:continue
  n=len(w)
  m,b,t=features(p,w)
  prot=np.zeros((18,n))
  for j,k in enumerate(w):
   q,s,v=stat(p,k);prot[q,j]=1.;prot[16,j]=s;prot[17,j]=v
  A.append(sp.vstack([sp.hstack([j*m for j in (1,2,3)]),sp.kron(sp.eye(3),t)]))
  B.append(np.r_[np.full(m.shape[0],3*x),h*x])
  D.append(sp.kron(sp.eye(3),prot*t))
  K,Q,L,R=np.array(list(w.values())).T
  co=[]
  for j,Y in enumerate((Q,L,R),1):
   S=(-1. if bon else a*j*(a*j-2))*K+(.5 if bon else a*a)*j*9/7140*Y
   co.extend(M*10/N*t*S)
   names.extend([(p,k,j)for k in w])
  C.extend(co);obj+=M*x*z
  U.append((n,b,x,t))
 G=sp.block_diag(A,format='csr');y=np.concatenate(B)
 D1=sp.hstack(D)
 y1=np.concatenate([target(i+1)*f for i,f in enumerate(h)])
 if profile:
  G=sp.vstack([G,D1]);y=np.r_[y,y1]
 H=sp.block_diag([sp.hstack([sp.eye(n)]*3)for n,*_ in U])
 ub=np.concatenate([np.full(n,x)for n,b,x,t in U])
 m0=np.concatenate([b for n,b,x,t in U])
 keep=m0>0
 G=sp.vstack([G,H.tocsr()[keep]])
 y=np.r_[y,ub[keep]]
 bd=[(0,x if i>=v else 0)for n,b,x,t in U for i in (1,2,3)for v in b]
 z=linprog(-1e7*np.array(C),A_eq=G,b_eq=y,A_ub=H,b_ub=ub,bounds=bd,method="highs-ds",options={'threads':1})
 if not z.success:raise ValueError(z.message)
 diag=dupper(delta,rho,a,bon=bon,weights=np.r_[1-beta,np.ones(10)])[0]
 extra=obj+np.array(C)@z.x
 if show:print('diag',round(diag,8),'joint',round(extra,8),'budget',round(diag+extra,8),flush=True)
 return diag+extra
if __name__=='__main__':
 for rho in [0.,.03,.08,.15,.2,.25,.3,.4,.55,1.]:
  file={p:(z,w)for p,z,w in priced('trial.d',rho*2/3)}
  A,B,E=list(file)[:3]
  print('rho',rho,flush=True)
  for bon in (True,):
   table(file,[A,E],[1-rho,rho],rho*2/3,rho,bon,.57/(1+rho),1)

