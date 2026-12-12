from hmcond import *
from svopt import features
from functools import cache
from scipy.sparse.linalg import lsqr
def test(m,full=False,rounds=3):
 c=m.C;npair=m.mult
 X=c.entries(3,3)if full else c.view(3,3)
 V=c.view(3,0);H=c.view(3,3)
 rmap={p:i for i,p in enumerate(V)}
 dmap={p:i for i,p in enumerate(X)}
 ids=np.array([rmap[c.canon(c.blades(p)[0])] for p in X])
 flip=np.array([dmap[c.canon(b,a)]for a,b in map(c.blades,X)])
 names={};co=[];ra=[];da=[]
 for j,p in enumerate(X):
  for y in c.delete(p):
   i=names.setdefault(y,len(names));co.append(i);ra.append(j);da.append(1.)
 A=sp.csr_matrix((da,(ra,co)),shape=(len(X),len(names)))
 z=np.array([c.depth(y)for y in X]);v=np.array([c.depth(y)for y in names])
 ht=np.array([rmap[c.canon(c.blades(p)[0])]for p in names]);t=np.array([c.depth(y)for y in V])
 M=(m.K.sum(axis=(1,2))*npair);k0=M[0];k1=M[1:m.d1];k2=M[m.d1:]
 d=np.array([dmap[p]for p in H])
 u=ids
 # centre exactly at k1(T)+k1(D)-k0, use this only on disjoint pairs
 F=np.zeros(len(X));F[d]=k2-k1[u[d]]-k1[u[flip[d]]]+k0
 def stats(d):
  return np.sqrt((z*d*d).sum()/z.sum()),z@abs(d)/z.sum(),max(d)
 print('all',full,len(V),len(X),len(names),stats(F),flush=True)
 S=sp.diags(np.sqrt(z))@A@sp.diags(1/np.sqrt(v))
 B=S+S[flip]
 price0=np.zeros(len(names))
 # pricing symmetric, scaled
 W={change((4,)+(2,)*8,c.blades(p)[0])[0]:i for i,p in enumerate(V)}
 F1,b,x=features((4,)+(2,)*8,W)
 a=.57
 def price(tot):
  co=x*(10/9139*(a*a-2*a)*k1+(2*k1-k0+tot)*a*a*90*578/9139/7140)
  m=linprog(-1e7*co,A_eq=F1,b_eq=3*np.ones(F1.shape[0]),bounds=np.stack((b,np.ones(len(x))),axis=1),method='highs-ds',options={'threads':1})
  return k0+co@m.x+.01583735
 def analysis(q):
  Z=F-A@q-(A@q)[flip]
  P=2*np.bincount(ht,v*q,minlength=len(V))*3/t/578
  if not full:
   # crude penalty per T for missing D, aggregate worst 156
   for j in range(len(V)):
    ix=np.flatnonzero(ht==j)
    left=156.;p=0.
    for k in ix[q[ix].argsort()]:
     add=min(left,3*v[k]/t[j]);p+=q[k]*add;left-=add
     if left<1e-4:break
    P[j]-=2*p/578
  # residual positive row sum, and max covering by pair
  g=3*np.bincount(ids,z*np.maximum(0.,Z),minlength=len(V))/t/578
  h=np.zeros(len(names));np.maximum.at(h,co,Z[ra])
  r=np.bincount(ht,v*h,minlength=len(V))/t/578
  print('res',np.round(stats(Z),7),'avg',round(t@P/t.sum(),6),'prices (base,pos,pair)',np.round([price(P),price(P+g),price(P+r)],7),flush=True)
  return Z,P
 analysis(price0)
 b0=F*np.sqrt(z)
 sol=lsqr(B,b0,atol=1e-7,btol=1e-7,iter_lim=80)
 print('lsqr',sol[2]);q=sol[0]/np.sqrt(v)
 Z,P=analysis(q)
 if full:
  # add positive part via steepest weighted dual descent
  for k in range(rounds):
   W2=1/np.maximum(.00005,np.abs(Z))
   W2*=np.where(Z>0,12,1)
   s=lsqr(sp.diags(np.sqrt(W2))@B,np.sqrt(W2)*b0,atol=1e-6,btol=1e-6,iter_lim=80)
   Z,P=analysis(s[0]/np.sqrt(v))
if __name__=='__main__':
 m=Model(Cases(8,4));test(m,False);test(m,True)

