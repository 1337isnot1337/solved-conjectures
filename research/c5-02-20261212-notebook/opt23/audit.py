from palette import *
import three
def actual(g,col):
 n=len(col)
 ids=np.indices((n,)*6).reshape(6,-1).T
 h=sum((g[ids[:,i],ids[:,j]]<<edgeid(i,j)) for i,j in it.combinations(range(6),2))
 s=sum(col[ids[:,i]]*3**i for i in range(6))
 U=S*(1<<15)+G
 val=np.argsort(U)
 ix=val[np.searchsorted(U[val],s*(1<<15)+h)]
 assert (G[ix]==h).all() and (S[ix]==s).all()
 return np.bincount(c[ix],minlength=D).astype(float)/n**6
x=actual(np.fromfunction(lambda i,j:((i-j)%5==1)|((i-j)%5==4),(5,5),dtype=int).astype(int),np.array([0,1,0,1,2]))
np.save('c5.npy',x)
R=three.sharpen()[0]
print('p V', x@p, np.ptp(R.toarray()),np.min(np.linalg.norm(R.toarray(),axis=1)))
for name in ('c5','shp','pal','pal29'):
 y=np.load(name+'.npy')
 print(name,'min',min(R@y),'loc',np.argmin(R@y),'max',max(R@y),'shape',R.shape,flush=True)
