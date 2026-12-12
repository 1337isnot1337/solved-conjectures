from cm import *
def examine(f):
 D=range(16)
 P=[[list(f[i]).index(c)for i in D] for c in range(1,16)]
 b=np.zeros(65536,dtype=np.int32)
 for p in P:
  mm=[(1<<i)+(1<<p[i])for i in D if i<p[i]]
  for k in (2,3):
   for v in it.combinations(mm,k):b[sum(v)]+=1
 outs=sets(9,3); pars=np.array([(i,j,outs.index(511^t^u)) for i,t in enumerate(outs)for j,u in enumerate(outs)if i<j and not t&u and j<outs.index(511^t^u)])
 for S in S6:
  S*=2
  if b[S]:continue
  C=[1<<i for i in D if S>>i&1];a=np.array([sum(v)for v in it.combinations(C,3)])
  vs=[1<<i for i in D if (65534^S)>>i&1]
  t=np.array([sum(y for j,y in enumerate(vs) if u>>j&1)for u in outs])
  M=b[1+t];L=b[65534^S^t];X=M+L
  h=b[1+a].sum();x=L.sum()-(6+b[S]);j=0
  g=pars[(X[pars]==0).all(1)];raw=(b[t[:,None]+a]).sum(1)
  y=raw[g].sum(1);m=y.min() if len(y)>0 else 20
  yield [h,x,X.sum(),(X>0).sum(),raw.sum(),raw[X==0].sum(),len(g),m,y.mean()if len(y)>0 else 20,m+h,(m+h<10)]
if __name__=='__main__':
 for s in open('examples'):
  tag,f=fac(s);z=np.array(list(examine(f)))
  np.save('side'+tag+'.npy',z)
  print(tag,len(z))
  for h in range(5):
   for x in range(3):
    t=z[(z[:,0]==h)&(z[:,1]==x)]
    if len(t)>0:print(h,x,len(t),np.round(t.mean(axis=0)[2:],2),t[:,8].max().round(2))
