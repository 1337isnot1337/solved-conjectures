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
 moments=np.array([[float(a==3 and j in s)for a,j in g]for s in sets]+[[(1-2*j/t)*int(a==3)for a,j in g]])
 means=moments@mu0
 F=np.vstack([np.zeros(len(g)),moments]);w=np.r_[1.,means]
 cross=F@C[:,:t]+np.outer(w,mu0[:t])
 K=F@C@F.T+np.outer(w,w)
 K-=cross@np.linalg.solve(C[:t,:t]+np.outer(mu0[:t],mu0[:t]),cross.T)
 P=moments[:,t:t+t+1]
 raw=[K]
 raw2=np.stack([P@atomcell(L.n,h,typ,3,3,l)@P.T for l in range(4)])
 for r in range(1,4):raw.append(np.tensordot(trans(9,3,3)[1][r],raw2,axes=1))
 from bankM import kernel,configs,schur
 for r,mat in enumerate(raw):
  n=L.n;data=configs(n,h,2);N=len(data)
  marks=list(range(t+1,N))
  G=kernel(n,h,typ,2,3,3)[r]
  W=np.zeros((len(P),N));W[:,:t+1]=P
  if r==0:
   k=kernel(n,h,typ,2,0,3)[r]
   z=kernel(n,h,typ,2,0,0)[r]
   G=np.block([[z,k],[k.T,G]])
   W=np.block([[np.r_[1./n,np.zeros(N-1)][None],np.zeros((1,N))],[np.zeros_like(W),W]])
   marks=list(range(1,N))+[i+N for i in marks]
  Z=schur(W@G@W.T,(W@G)[:,marks],G[marks][:,marks])
  assert np.linalg.eigvalsh(mat-Z).min()>-1e-5
  raw[r]=Z[:,:,None]*sy.one
 Msum=[np.zeros_like(L.N[r])for r in range(4)]
 sy.bandres={}
 total=[np.zeros_like(L.H[r])for r in range(4)]
 for a,b in bands:
  star=b<34
  # e weights B,U,E and if star, S and F=S E
  v=(np.arange(28,85)>=a)&(np.arange(28,85)<=b)
  wt=L.dist[v];f=np.arange(a,b+1)/84.;mass=sum(wt)
  n=(6 if star else 4)+len(ends)+1
  H=[]
  for r in range(4):
   m=sy.mat(n-int(r>0),('b9',a,r))
   sy.psd.append((('band',a,r),m))
   idx=list(range(len(total[r])))+[len(m)-1]
   Msum[r]+=m[idx][:,idx]
   u=np.zeros((n,n,len(sy.one)));u[int(r>0):,int(r>0):]=m
   H.append(u)
  I=np.eye(n)
  p,x,y,z=I[:4]
  sy.bandres[a]=H[0][0]
  extra=list(I[(6 if star else 4):-1])
  D=I[-1]
  U=[z,*extra,y-z-sum(extra)]
  L.byband.append((a,H,U,I))
  proj=np.stack([p]+U+[D])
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
  mid=D-z-(1-2/t)*(U[1]-U[3])+U[4]
  non.extend([(1-4/t)*U[2]+s*mid for s in (1,-1)])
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
 for i,m in enumerate(Msum):
  sy.psd.append(((i,"bandout"),raw[i]))
  for k,row in enumerate(m):
   for j in range(k+1):sy.eq.append(row[j]-L.N[i][k,j])


