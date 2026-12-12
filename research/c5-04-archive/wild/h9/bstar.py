from nocat import trans,anchors
import numpy as np
def bandsJ(L,typ,common,atomcell,cut=(1,3),bands=[(28,33),(34,39),(40,84)]):
 sy=L.sy
 h=L.h;t=(L.n-h)//3
 g,mu0,C,M=common(L.n,h,typ)
 cut=(1,t-2,t-1)
 L.byband=[]
 ends=sorted(set(k for k in cut if k<t))
 sets=[(0,)]+[tuple(range(i+1,j+1))for i,j in zip([0]+ends,ends+[t])]
 moments=np.array([[float(a==3 and j in s)for a,j in g]for s in sets])
 means=moments@mu0
 F=np.vstack([np.zeros(len(g)),moments]);w=np.r_[1.,means]
 cross=F@C[:,:t]+np.outer(w,mu0[:t])
 K=F@C@F.T+np.outer(w,w)
 K-=cross@np.linalg.solve(C[:t,:t]+np.outer(mu0[:t],mu0[:t]),cross.T)
 P=moments[:,t:t+t+1]
 raw=[K]
 raw2=np.stack([P@atomcell(L.n,h,typ,3,3,l)@P.T for l in range(4)])
 for r in range(1,4):raw.append(np.tensordot(trans(9,3,3)[1][r],raw2,axes=1))
 for r,mat in enumerate(raw):raw[r]=mat[:,:,None]*sy.one
 sy.bandres={}
 total=[np.zeros_like(L.H[r])for r in range(4)]
 for a,b in bands:
  star=b<34
  # e weights B,U,E and if star, S and F=S E
  v=(np.arange(28,85)>=a)&(np.arange(28,85)<=b)
  wt=L.dist[v];f=np.arange(a,b+1)/84.;mass=sum(wt)
  n=(6 if star else 4)+len(ends)
  H=[]
  for r in range(4):
   m=sy.mat(n-int(r>0),('b9',a,r))
   sy.psd.append((('band',a,r),m))
   total[r]+=m[:len(total[r]),:len(total[r])]
   u=np.zeros((n,n,len(sy.one)));u[int(r>0):,int(r>0):]=m
   H.append(u)
  I=np.eye(n)
  p,x,y,z=I[:4]
  sy.bandres[a]=H[0][0]
  extra=list(I[(6 if star else 4):])
  U=[z,*extra,y-z-sum(extra)]
  L.byband.append((a,H,U,I))
  proj=np.stack([p]+U)
  for r in range(4):
   A=proj[int(r>0):]
   raw[r]-=np.tensordot(A,np.tensordot(A,H[r],axes=1),axes=(1,1))
  S=I[4] if star else 0*x
  def bil(A,c,d):return np.einsum('i,j,ijk->k',c,d,A)
  def mu(d):return d@H[0][0]
  sy.eq.extend((H[0][0,0]-mass,H[0][0,1]-f@wt,H[0][1,1]-(f*f)@wt))
  if a<=42:
   co=np.zeros(len(wt));s=min(b,42)+1-a;co[:s]=np.array(anchors())[a-28:a-28+s]
   sy.ge.append(H[1][1,1]-co@wt)
  non=[p-x,x-S,y-x,*U,3*x-z]
  if star:
   Z=I[5]
   non=[p-x,x-S,S,y-x,*U[1:],z-Z,Z,3*S-Z,3*(x-S)-z+Z]
   sy.eq.extend(H[0][4]-H[0][0]/3)
   for r in (2,3):sy.eq.extend(H[r][4,1:])
   sy.eq.extend((H[1][4,4]-mass*2/9,H[1][4,1]-(mass-mu(x))/3))
  for d in non:
   m=mu(d);c=bil(H[0],x,d)
   sy.ge.extend((m,c-a*m/84,b*m/84-c))
  err=(sum(t[3,3]for t in H)-mu(z))/2
  sy.ge.append(err)
  for l in range(4):
   A=sum(w*H[r]for r,w in enumerate(trans(9,3,3)[0][l]))
   for i,d in enumerate(non):
    for g in non[:i+1]:sy.ge.append(bil(A,d,g))
   for u in ([S-Z,x-S-z+Z]if star else[x-z]):
    for d,k in [(p-x,1),(x-S,1),(y-x,39),(z,3)]+([(S,1)]if star else [])+[(j,L.n)for j in U[1:]]:
     sy.ge.append(bil(A,u,d)+k*err)
   if star and not l:sy.eq.append(bil(A,Z,Z))
   if l==3:
    for d in U[1:]:
     sy.eq.append(bil(A,x,d)-mu(d))
     sy.ge.append(bil(A,d,d)-mu(d))
    sy.eq.extend((A[1,1]-mu(x),A[1,2]-mu(y),A[1,3]-mu(z)))
    sy.ge.extend((A[2,2]-mu(y),A[2,3]-A[3,3],39*(mu(y)-mu(x))-A[2,2]+mu(y),mu(x)-mu(z)+err))
    if star:
     sy.eq.extend((A[4,3]-mu(Z),A[4,5]-mu(Z),A[5,3]-A[5,5],A[1,5]-mu(Z)))
     sy.ge.extend((mu(S-Z)+err,mu(x-S-z+Z)+err))
   # Uniform conditioned intersection of 3 triples with a marked triple
   if l==1:
    for d in non:sy.ge.append(bil(A,d,x)-mu(d)/3)
 for i,m in enumerate(total):
  sy.psd.append(((i,"bandout"),raw[i]))
  for k,row in enumerate(m):
   for j in range(k+1):sy.eq.append(row[j]-L.H[i][k,j])

def star6(L,Y,typ,common,atomcell):
 sy=L.sy;n=L.n;t=(n-6)//3
 if t<5:return
 g,mu0,C,M=common(n,6,typ)
 sets=[(0,),(1,),tuple(range(2,t)),(t-1,),(t,)]
 sets[2]=tuple(range(2,t-1))
 moments=np.array([[float(a==3 and j in s)for a,j in g]for s in sets])
 means=moments@mu0;F=np.vstack([np.zeros(len(g)),moments]);w=np.r_[1.,means]
 cross=F@C[:,:t]+np.outer(w,mu0[:t]);K=F@C@F.T+np.outer(w,w)
 K-=cross@np.linalg.solve(C[:t,:t]+np.outer(mu0[:t],mu0[:t]),cross.T)
 P=moments[:,t:t+t+1]
 raw=[K]
 raw2=np.stack([P@atomcell(n,6,typ,3,3,l)@P.T for l in range(4)])
 for r in range(1,4):raw.append(np.tensordot(trans(6,3,3)[1][r],raw2,axes=1))
 H=[]
 o,z,u,v,r2,w,e=np.eye(7)
 keys=np.stack([u,v,r2,w,e])
 total=keys.sum(axis=0)
 def dot(A,c,d):return np.einsum('i,j,ijk->k',c,d,A)
 for r in range(4):
  cols=([o]if r==0 else [])+([z]if r<2 else [])+[u+(-1)**r*e,v+(-1)**r*w]+([r2]if r%2==0 else [])
  W=np.array(cols);X=sy.mat(len(W),('sv',r))
  sy.psd.append((('sv',r),X))
  mat=np.tensordot(W.T,np.tensordot(W.T,X,axes=1),axes=(1,1));H.append(mat)
  ix=([0]if not r else [])+list(range(2,7))
  # for K rank symmetry use independent representatives only
  keep=([0]if r==0 else [])+([1,2,3]if r==0 else ([0,1,2]if r==2 else [0,1]))
  Q=raw[r][:,:,None]*sy.one-mat[ix][:,ix]
  sy.psd.append((('sv-out',r),Q[keep][:,keep]))
  # Old P,U,E entries
  old=([((0,'P'),o)]if not r else [])+([((3,'U'),total)]if r%2==0 else [])+[((3,'E'),u)]
  for i,(p,a)in enumerate(old):
   for k,b in old[:i+1]:sy.eq.append(dot(mat,a,b)-L.H[r][L.idx[r][p],L.idx[r][k]])
 def mu(d):return dot(H[0],o,d)
 sy.eq.append(mu(z)-sum(wt*(84-28-k)/168 for k,wt in enumerate(Y.dist[:6])))
 sy.ge.extend((mu(z)/2-H[0][1,1],H[0][1,1]-H[1][1,1]))
 # all nine-frame conditional equations
 r0=0;star=0
 for band,mats,components,bit in Y.byband:
  hit=np.array([dot(mats[0],bit[0],d)-sum(c*dot(mats[r],bit[1],d)for r,c in enumerate(trans(9,3,3)[0][0]))for d in components])
  r0+=hit
  if band==28:
   star=np.array([dot(mats[0],bit[0],d)for d in components])
   core=np.array([sum(c*dot(mats[r],bit[4],d)for r,c in enumerate(trans(9,3,3)[0][3]))for d in components])
   bad=np.array([sum(c*dot(mats[r],bit[1]-bit[4],d)for r,c in enumerate(trans(9,3,3)[0][0]))for d in components])
 # Y bins [0,1,2..t-3,t-2,t-1]
 for j,k in ((0,0),(1,1),(t-2,3),(t-1,4)):
  if j!=t-2:sy.eq.append(r0[k]-(t-j)/t*mu(keys[k if j<=1 else 3]))
 def map6(L):return [L[0],L[1],L[2]+L[3],L[4],sy.one*0]
 # side avoiding T has the same size index; the other side has index t-j.
 lo=map6(core-bad);mid=map6(core);extra=map6((star-core)/2)
 for j,d in enumerate(keys):
  x=dot(H[0],z,d)+dot(H[1],z,d)
  sy.ge.extend((x-lo[j],mid[j]+extra[4-j]-x))
 # for any split witnesses with j external chosen, at most j/t stars on its opposite
 for l in range(4):
  A=sum(wt*H[r]for r,wt in enumerate(trans(6,3,3)[0][l]))
  non=[o,z,total-o,*keys]
  for i,a in enumerate(non):
   for b in non[:i+1]:
    sy.ge.append(dot(A,a,b))
  if l==3:
   for d in keys:sy.ge.append(dot(A,d,d)-mu(d))

   # correction: s U - Z U <= max(J)/t U
 sy.star=H

