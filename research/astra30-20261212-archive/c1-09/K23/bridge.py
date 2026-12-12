from m3cert import *
t0=time.time()
gamma,lab,trip,B0=pickle.load(open('layout.pkl','rb'))
B4,B3=pickle.load(open('b4.pkl','rb'))
q0,lam=pickle.load(open('strict.pkl','rb'));lam=lam[:-1]
B=dual()
def finite():
 i,j=np.nonzero(B0)
 x=list(i);y=list(j);v=list(-B0[i,j].astype(float))
 for b,(kind,h,s,t,j,c) in enumerate(lab,len(gamma)+len(maps)):
  T,look,J,_=trip[kind,h]
  f=6*((h==c)+(s[j]==c)+(t[j]==c))-3
  for w in range(len(T)):
   k=J[look[s],look[t],w]
   x.append(b);y.append(n+k);v.append(f/o[k])
 return sp.csc_matrix((v,(y,x)),shape=B.shape)
C=finite()
def fc(Q):
 qp=np.zeros(n);qt=np.zeros(n);qr=np.zeros(m)
 for j,(label,l,V)in enumerate(Q):
  W=(V.T*l)@V
  if j<4:
   S,P,v=D[label]
   mv=np.bincount(P.ravel(),weights=W.ravel())/v
   qp+=B4[label]@mv
   if j==0:qt+=2*(B3@mv)
  else:
   name,h,s,k,I,mult=PSD[j-4]
   np.add.at(qr,I,np.repeat(W.diagonal(),k))
 return np.r_[qp,qr/o],np.r_[qt,np.zeros(m)]
def integer(Q,S=1000,eps=1.e-5):
 res=[]
 for name,l,V in Q:
  M=np.rint(V[l>eps]*np.sqrt(l[l>eps,None])*S)
  M=M[np.any(M,axis=1)]
  res.append((name,np.ones(len(M))/S**2,M))
 return res
def score(Q,alpha):
 y=np.concatenate(costs(Q))+B@alpha
 c,t=fc(Q);c+=C@alpha
 return y,c,t
def summary(Q,alpha):
 y,c,t=score(Q,alpha)
 print('a',abs(alpha).max(),'base',y[:n].max(),y[n:].max(),'corr',c[:n].max(),c[n:].max(),'D3',t.max())
 if max(y)>=0:return None
 k=c/(-y);w=t/(-y)
 d=4+np.ceil(.5*(k-1+np.sqrt((k+1)**2+4*w))).astype(int)
 print('threshold',d[:n].max(),d[n:].max(),'median',np.median(d),'t=',time.time()-t0)
 return d.max()
def improve(Q,N,eps=0.05,box=1.e5):
 y=np.concatenate(costs(Q));c,t=fc(Q)
 U=C/(N-4)+B;z=y+c/(N-4)+t/((N-4)*(N-3))
 H=sp.vstack((B,U));F=sp.hstack((H,np.ones((H.shape[0],1)))).tocsc()
 obj=np.zeros(F.shape[1]);obj[-1]=-1
 rhs=-np.r_[y,z]
 res=linprog(obj,A_ub=F,b_ub=rhs,bounds=(-box,box),options={'threads':1},method='highs-ipm')
 if res.success:
  print('N',N,'margin',res.x[-1],'actual',(rhs-H@res.x[:-1]).min(),'time',time.time()-t0,flush=True)
  if res.x[-1]>0:
   summary(Q,res.x[:-1])
   pickle.dump((Q,res.x[:-1]),open(f'strict{N}.pkl','wb'))
 else:print('failure',res.message)
 return res
if __name__=='__main__':
 summary(q0,lam)
 for S in [100,500,1000,10000]:
  summary(integer(q0,S),np.rint(lam*S**2)/S**2)
 for N in map(int,sys.argv[1:]):
  improve(q0,N)

