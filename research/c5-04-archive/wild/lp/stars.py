import numpy as np,math,itertools as it
exec(open('../stats.py').read().split('for s in open')[0])
def groupings(s):
 if not s:yield [];return
 a=s&-s
 for i,j in it.combinations([u for u in range(12) if (s^a)>>u&1],2):
  m=a|(1<<i)|(1<<j)
  for l in groupings(s^m):yield [T[m]]+l
Q=np.array(list(groupings(4095)))
T2=np.array([[t&p==p for t in TT]for p in sets(12,2)],int)
T1=np.array([[t&p==p for t in TT]for p in sets(12,1)],int)
def score(f):
 D=range(16)
 P=[[list(f[i]).index(c)for i in D] for c in range(1,16)]
 b=np.zeros(65536,dtype=np.int32)
 for p in P:
  mm=[(1<<i)+(1<<p[i])for i in D if i<p[i]]
  for k in (2,3):
   for v in it.combinations(mm,k):b[sum(v)]+=1
 for ra in sets(16,4):
  if not ra&1 or b[ra]:continue
  U=[1<<i for i in D if not ra>>i&1]
  tt=np.array([sum(v for i,v in enumerate(U)if t>>i&1)for t in TT])
  F=b[tt|1];Z=b[tt|(ra^1)];H=(F>0).astype(int);G=((Z>0)&(F==0)).astype(int)
  Hs=H[Q].sum(1);Gs=G[Q].sum(1)
  N=np.bincount(Gs[Hs==0],minlength=5)
  sc=2*N.sum()-(np.array([0,5,10/3,5/2,2])@N)
  sc2=2*N.sum()-(np.array([0,5,10/3,5/2,10])@N)
  x=H.sum();y=G.sum()
  yield [x,y,N.sum(),sc,sc2,2*N.sum()-5*(N.sum()-N[0]),*N,np.var(T1@H),np.var(T2@H),np.var(T1@G),np.var(T2@G), (F>0)@Z, np.sum(np.maximum(Z-1,0))]
for s in open('../examples'):
 tag,f=fac(s)
 x=np.array(list(score(f)))
 print(tag,len(x),'h z R margin cubic simple 0 1 2 3 4 v1f v2f v1z v2z ov dup',flush=True)
 for y in [x.min(0),x.mean(0),x.max(0),x[np.argmin(x[:,3])]]:print(' '.join('%.4g'%v for v in y),flush=True)
 np.save('star'+tag+'.npy',x)
