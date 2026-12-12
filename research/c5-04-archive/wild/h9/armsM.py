from nocat import trans
from functools import cache
import numpy as np
def armPSD(P,L):
 h=P.h;sy=P.sy;zero=L.zero
 if h<9 or h>24:return
 # Site quantities at a triple A on remaining h-3 points; x,y denote B_A,B_{AT}, v,w denote U_A,U_{AT}.
 # PARENT indices: 0=1,1=E_A,2=x,3=y,4=v,5=w
 arm=[(0,'P',0),(3,'E',0),(3,'B',0),(6,'B',1),(3,'U',0),(6,'U',1)]
 @cache
 def parent(i,j,l):
  a,p,x=arm[i];b,r,y=arm[j]
  if not a and not b:return P.p
  if not a:return parent(j,0,l)
  if not b:
   return P.mean(a if a*2<=h else h-a,p)
  z=l+3*x*y
  if a*2>h:a,z=h-a,b-z
  if b*2>h:b,z=h-b,a-z
  return P.x(a,b,z,p,r)
 def against(i,r='B'):
  if not i:return P.mean(3,r)
  a,p,x=arm[i];z=3*x
  if a*2>h:a,z=h-a,3-z
  return P.x(3,a,z,r,p)
 # extended child keys 0=1,1=E,2=B,3=U,4=x,5=y,6=v
 keys=[(0,'P'),(3,'E'),(3,'B'),(3,'U')]
 z0,ze,zb,zu,zx,zy,zv=np.eye(7)
 cz=np.stack([z0,ze,zx,zy,zv,zu-zv])
 @cache
 def G(r):
  old=[i for i,k in enumerate(keys)if k in L.idx[r]]
  keep=old+[4,5,6]
  mat=np.zeros((7,7,len(sy.one)))
  for i in keep:
   for j in keep:
    if j>i:continue
    val=L.H[r][L.idx[r][keys[i]],L.idx[r][keys[j]]] if i<4 else sy.var(('arm',h,r,i,j))
    mat[i,j]=mat[j,i]=val
  sy.psd.append(((h,r,'arm'),mat[keep][:,keep]))
  return mat
 def project(M):
  return np.tensordot(cz,np.tensordot(cz,M,axes=1),axes=(1,1))
 for r in range(4):
  no=np.array([[sum(w*parent(i,j,l)for l,w in enumerate(trans(h-3,3,3)[1][r])) if i*j else
                  (parent(i,j,0)if not r else zero) for j in range(6)]for i in range(6)])
  diff=no-project(G(r))
  if not r:
   sy.eq.extend([against(i)-diff[0,i]for i in (2,3,4)])
   extra=np.array([against(i,'U') for i in range(6)])
   d=np.zeros((7,7,len(sy.one)));d[:6,:6]=diff;d[6,:6]=d[:6,6]=extra;d[6,6]=P.x(3,3,3,'U','U')
  else:d=diff[1:,1:]
  sy.psd.append(((h,r,'lostarm'),d))
 def vs(X,i,j):
  return np.einsum('i,j,ijk->k',i,j,X)
 def nonneg(X,fs,l):
  for i,a in enumerate(fs):
   for b in fs[:i+1]:
    val=vs(X,a,b)
    sy.ge.append(val)
 for l in range(4):
  M=sum(w*G(r)for r,w in enumerate(trans(h-3,3,3)[0][l]))
  H=np.array([[parent(i,j,l)for j in range(6)]for i in range(6)])-project(M)
  o,e,x,y,v,w=np.eye(6)
  if l==3:
   for f,g in ((zx,zx-z0),(zy,zy-z0),(zx,zb-z0),(zy,zb-z0),(zv,zx-z0),(zu-zv,zy-z0),(ze,zx-z0)):
    sy.eq.append(vs(M,f,g))
   sy.eq.append(vs(M,zx,zy)-vs(M,z0,zx+zy-zb))
   sy.ge.extend((vs(M,zv,zv-z0),vs(M,zu-zv,zu-zv-z0),vs(M,zv-ze,zv-ze-z0),
                 vs(H,v,v-o),vs(H,w,w-o),vs(H,v-e,v-e-o)))
  nonneg(M,[z0-zb,zb-zx,zb-zy,zx+zy-zb,zv-zx,zu-zv-zy,ze,zv-ze],l)
  nonneg(H,[o-x,x,y,o-y,v-x,w-y,e,v-e],l)
  err=(L.x(3,3,3,'E','E')-L.mean(3,'E'))*.5
  for f in [z0-zb,zb-zx,zb-zy,zx+zy-zb]:
   sy.ge.append(vs(M,zx-ze,f)+err)
  for f in [zv-zx,zu-zv-zy]:
   sy.ge.append(vs(M,zx-ze,f)+L.n*err)
 L.arms=[G(r)for r in range(4)]

