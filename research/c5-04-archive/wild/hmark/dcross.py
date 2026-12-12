from mKernel import *
def foundation(sy,rho,delta,n=39):
 W=comb(n,2);N=comb(n,3);one=sy.one
 m=one-delta
 # moments normalized
 h3=rho-delta;h2=3*delta-2*rho;h1=m-h2-h3
 sy.hist=[h1,h2,h3];sy.rho=rho;sy.delta=delta
 freq=sy.var(('freqD',))
 point=sy.var(('degreesD',))
 # freq upper by secant, point likewise
 sy.psd.append((('freqD',0),np.array([[one,m],[m,freq]])))
 sy.ge.extend((one-4*delta/3-freq,one-4*delta/3-point,point-freq))
 px=3*W/n;N3=m*W;N2=6*W*h1;N1=n*px*px*point-3*N3-2*N2;N0=W*W*freq-N3-N2-N1
 sy.RD=[v/N/(comb(3,i)*comb(n-3,3-i)) for i,v in enumerate((N0,N1,N2,N3))]
 sy.ge.extend(sy.RD)
 sy.D=m*W/N
@cache
def ratio(n,s,l):
 M=0.;W=0.
 for i,r in product(range(2),repeat=2):
  j=3-r-2*i
  for u in range(i+1):
   v=l-2*u-(s%2)*r;w=s//2-u-v
   if v<0 or v>j or w<0:continue
   q=comb(j,v)*comb(n//2-i-j,w)/comb(3,l)/comb(n-3,s-l)
   M+=(n-6 if i+r==0 else(3 if i+r==1 else 0))*q
   W+=(-1 if i+r==1 else 1)*q
 return M,W
def initD(L,typ):
 sy=L.sy;n=L.n;h=L.h;t=(n-h)//3
 g,mu,C,M=common(n,h,typ)
 W=comb(n,2)/comb(n,3)
 def cor(a,j,l):
  x,y=ratio(n,a+3*j,l)
  return comb(t,j)*(x*sy.D+y*W*sy.one)
 def pair(a,p,l):
  if p=='D':return sy.RD[l]
  if p=='P':return sy.D
  return sum((cor(a,j,l)for j in (range(t+1)if p=='U'else (0,))),L.zero)
 L.JD={}
 for r in range(4):
  ix=L.idx[r];G=L.H[r]
  N=len(ix)
  d=np.array([sy.var(('D',h,r,k))for k in range(N+1)])
  L.JD[r]=d
  X=np.zeros((N+1,N+1,len(sy.one)));X[:N,:N]=G;X[N,:]=X[:,N]=d
  sy.psd.append(((h,r,'withD'),X))
  raw=L.obs[r]
  Y=np.zeros((len(raw)+1,len(raw)+1,len(sy.one)))
  Y[:-1,:-1]=zker(h,typ,raw,r,n)@sy.mix
  z=np.array([sum((v*pair(a,p,l)for l,v in enumerate(trans(h,3,a)[1][r])),L.zero)for a,p in raw+[(3,'D')]])
  if r==0:
   A=np.array([[float(a==b and(p=='U'or j==0))for b,j in g]for a,p in raw if a])
   F=np.vstack([np.zeros(len(g)),A])
   Gm=F@C[0][:,:t]+np.outer(np.r_[1.,A@mu],mu[:t])
   V=C[0][:t,:t]+np.outer(mu[:t],mu[:t])
   R=np.linalg.solve(V,Gm.T).T
   z[:-1]-=R@np.stack([cor(0,j,0)for j in range(1,t+1)])
  Y[-1,:]=Y[:,-1]=z
  sub=[ix[k]for k in raw]+[-1]
  sy.psd.append(((h,r,'Dout'),Y-X[sub][:,sub]))
 def ent(r,a,p,b,q):
  if p=='D' or q=='D':
   k=(b,q)if p=='D'else(a,p)
   if k[1]=='D':return L.JD[r][-1]
   x=L.idx[r].get(k)
   return L.JD[r][x]if x is not None else L.zero
  if r not in L.idx or (a,p)not in L.idx[r]or(b,q)not in L.idx[r]:return L.zero
  return L.H[r][L.idx[r][a,p],L.idx[r][b,q]]
 L.eD=ent
 @cache
 def val(a,p,b,q,l):
  return sum((u*ent(r,a,p,b,q)for r,u in enumerate(trans(h,a,b)[0][l])),L.zero)
 L.vD=val
 D=ent(0,0,'P',3,'D');L.D=D
 E=L.mean(3,'E');U=L.mean(3,'U');B=L.mean(3,'B')
 sy.eq.extend((val(3,'D',3,'D',3)-D,val(3,'D',3,'B',3)-D,val(3,'D',3,'E',3)-E))
 sy.ge.extend((D,sy.D-D,B-D,U-B-E+D,E-D,3*D-E))
 ee=val(3,'E',3,'E',3)
 bins=[(6*D-5*E+ee)/2,4*E-3*D-ee,(ee-3*E+2*D)/2]
 L.histD=bins
 for y,v in zip(bins,sy.hist):sy.ge.extend((y,W*v-y))
 if h==6:sy.ge.append(U-B-2*(E-D))
 for a in L.v:
  z=[(0,'P'),(3,'B'),(3,'U'),(3,'E'),(3,'D')]
  w=[(0,'P'),(a,'B'),(a,'U')]+([(3,'E'),(3,'D')]if a==3 else [])
  p,b,u,e,d=np.eye(5)
  xx=[p-b,b-d,u-b-e+d,e-d,3*d-e]
  yy=xx if a==3 else [r[:3]for r in [p-b,b,u-b]]
  for l in range(min(3,a)+1):
   A=np.array([[val(*k,*r,l if k[0]*r[0] else 0)for r in w]for k in z])
   for i,v in enumerate(xx):
    for j,w0 in enumerate(yy):
     if a==3 and j>i:continue
     sy.ge.append(np.einsum('i,j,ijk->k',v,w0,A))
def nextD(P,L):
 h=P.h;sy=P.sy
 sy.eq.append(P.D-L.D-P.vD(3,'B',3,'D',0))
 sy.ge.extend((u-v for u,v in zip(P.histD,L.histD)))
 def arms(a,p):
  if a==0 or p in ('E','D'):return [(a,p,0,0)]
  return [(a,p,0,0)]+[(h-a-3,p,1,1)if 2*(a+3)>h else(a+3,p,1,0)]
 def joint(a,p,b,q,l):
  Y=P.zero
  for u,i,e,r in arms(a,p):
   for v,j,f,s in arms(b,q):
    k=l+3*e*f
    if r:k=b+3*f-k
    if s:k=u-k
    Y=Y+P.vD(u,i,v,j,k)
  return Y
 for r in range(4):
  cols=[(a,p)for a,p in L.obs[r]if a<=3]+[(3,'D')]
  G=np.array([[sum((w*joint(a,p,b,q,l)for l,w in enumerate(trans(L.h,a,b)[1][r])),P.zero)-L.eD(r,a,p,b,q)for b,q in cols]for a,p in cols])
  sy.psd.append(((h,r,'Dloss'),G))

