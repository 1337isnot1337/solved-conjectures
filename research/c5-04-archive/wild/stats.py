import itertools as it,numpy as np,math
def sets(n,k):
 return [sum(1<<u for u in x)for x in it.combinations(range(n),k)]
def fac(s):
 tag,*vals=s.split();u=np.zeros((16,16),dtype=int)
 for (i,j),v in zip(it.combinations(range(16),2),vals):
  u[i,j]=u[j,i]=int(v)
 return tag,u
SS=[s for s in sets(12,6) if s&1];TT=sets(12,3);T={t:i for i,t in enumerate(TT)}
def triples(s):
 p=s&-s
 for a,b in it.combinations([i for i in range(12) if ((s^p)>>i&1)],2):
  yield T[p|(1<<a)|(1<<b)],T[s^p^(1<<a)^(1<<b)]
X=np.array([list(triples(s)) for s in SS]);Y=np.array([list(triples(s^4095))for s in SS])
def mat(P,ss):
 return np.array([[sum(1<<i for i in range(len(P)) if 1<<i&s and 1<<int(p[i])&s)==s for p in P]for s in ss])
def rows(f):
 D=range(16)
 P=[[list(f[i]).index(c)for i in D] for c in range(1,16)]
 def closed(s):
  return sum(sum(1<<i for i in range(16) if 1<<i&s and 1<<p[i]&s)==s for p in P)
 b={s:closed(s) for k in (4,6) for s in sets(16,k)}
 for ra in sets(16,4):
  if not ra&1 or b[ra]:continue
  U=[1<<i for i in D if not (ra>>i&1)]
  def lift(t):return sum(v for i,v in enumerate(U)if t>>i&1)
  F=np.array([b[1|t]+b[(ra^1)|t] for t in map(lift,TT)])
  M=np.array([b[s]+b[(65535^ra)^s] for s in map(lift,SS)])
  assert M.sum()==96 and F.sum()==75
  a=F[X];b1=F[Y]
  c=(a.sum(axis=2)==0).sum(axis=1); d=(b1.sum(axis=2)==0).sum(axis=1); w=c*d
  N=w.sum()/3; m=(F>0).sum(); J=(M>0)
  h=a.sum((1,2))+b1.sum((1,2))
  opt=np.sort(w)[-96:].sum()
  yield [m,J.sum(),N,w[J].sum(),M@w, N-M@w, opt,N-opt,N/opt,np.var(c+d),np.var(h),np.max(h),np.min(h),h@M/96,(c+d)@M/96]
for s in open('examples'):
 tag,f=fac(s); print(tag,flush=True)
 x=np.array(list(rows(f)))
 print('m s N bad cost margin opt gap ratio Vcd Vh maxh minh avgh avgcd')
 for y in [x.min(0),x.mean(0),x.max(0),x[np.argmin(x[:,5])]]: print(' '.join('%.3g'%v for v in y),flush=True)
