exec(open('stats.py').read().split('for s in open')[0])
T2=np.array([[t&p==p for t in TT]for p in sets(12,2)],int)
T1=np.array([[t&p==p for t in TT]for p in sets(12,1)],int)
S2=np.array([[(s&p)in(0,p) for s in SS]for p in sets(12,2)],int)
S3=np.array([[(s&t)in(0,t) for s in SS]for t in TT],int)
S3pw=S3.astype(float)
XX=np.zeros((462,462),float)
for j,s in enumerate(SS):
 XX[j]=np.bincount(np.arange(462),[(s&t).bit_count()==3 for t in SS])
def measures(f):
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
  vals=[0]*4096
  for i in range(1,4096):vals[i]=vals[i&(i-1)]|U[(i&-i).bit_length()-1]
  tt=np.array([vals[t] for t in TT]);ss=np.array([vals[s] for s in SS])
  F=b[tt|1]+b[tt|(ra^1)];M=b[ss]+b[ss^(65535^ra)];J=(M>0).astype(int);F0=(F>0).astype(int)
  c=(F0[X].sum(axis=2)==0).sum(axis=1);d=(F0[Y].sum(axis=2)==0).sum(axis=1);w=c*d
  N=w.sum()/3;m=F0.sum()
  d1=T1@F0;d2=T2@F0
  r=S2@J;r3=S3@J
  orderU=F0@S3
  p=(F0[X].prod(axis=2).sum(axis=1)+F0[Y].prod(axis=2).sum(axis=1))
  yield [m,J.sum(),N,N-J@w,N-M@w, d1.max(), (d1@d1-9*m*m/12), (d2@d2-9*m*m/66), np.var(r),np.var(r3),orderU@J/J.sum(),p@J/J.sum(), d2.max(),np.sum(F*(F-1))//2,np.sum(M*(M-1))//2, J@XX@J]
for s in open('examples'):
 tag,f=fac(s)
 x=np.array(list(measures(f)))
 print(tag,'m s N marg marM maxd E1 E2 B2v B3v h p dpmax dupT dupM pairs')
 for y in [x.min(0),x.mean(0),x.max(0),x[np.argmin(x[:,0])]]:print(' '.join('%.4g'%v for v in y))
 np.save(tag+'.npy',x)
