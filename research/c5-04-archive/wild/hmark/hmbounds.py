from hmopt import *
def sample(m):
 n=39;L=m.C;t=m.t
 K=m.K
 z=K[0].sum()
 h=K[1:m.d1].sum(axis=(1,2))
 g=K[m.d1:].sum(axis=(1,2))
 w=m.w[1:m.d1]/t;v=m.w[m.d1:]/(t*(t-1))
 r=m.mult
 cov=np.zeros_like(h);idx={p:i for i,p in enumerate(L.view(3,0))}
 jj=np.array([idx[L.canon(L.blades(k)[0])]for k in L.view(3,3)])
 cov=np.bincount(jj,v*g,minlength=len(w))/w
 print('raw',L.base,z*r,'max',max(h*r),'std',np.sqrt(w@((h-z)**2))*r,np.sqrt(v@((g-z)**2))*r,'covdiff',np.sqrt(w@((cov-h)**2))*r)
 def approx(keys,s,u):
  P=defaultdict(list)
  for i,k in enumerate(keys):
   for f in L.delete(k,len(k)==-1 or keys[0] in p2):P[f].append((i,1))
  a=[];b=[];c=[]
  for i,arr in enumerate(P.values()):
   for j,d in arr:a.append(i);b.append(j);c.append(d)
  M=sp.csr_matrix((c,(b,a)),shape=(len(keys),len(P)))
  from scipy.sparse.linalg import lsqr
  W=np.sqrt(u)
  z=lsqr(M.multiply(W[:,None]),s*W,atol=1e-9,btol=1e-9)
  d=s-M@z[0]
  print(' rms',np.sqrt(u@(d*d))*r,'l1',u@np.abs(d)*r,'hi',max(d)*r,'hi99',np.percentile(d,99)*r)
  return d
 p2=set(L.view(3,3))
 d=approx(L.view(3,0),h,w)
 e=approx(L.view(3,3),g,v)
 e=.5*(e+e[np.array([({p:i for i,p in enumerate(L.view(3,3))})[L.canon(y,x)] for x,y in []])])if False else e
if __name__=='__main__':
 for s,L in [(2,2),(8,4)]:sample(Model(Cases(s,L)))

