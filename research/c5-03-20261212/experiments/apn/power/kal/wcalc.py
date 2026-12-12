from dred import *
def step(m):
 d=red(m); globals().update(d);q=2**m
 # D= sum_X+Y+Z=1 wt T(1/P)
 y=k[None,2:];x=k[2:,None];zz=x^y^1
 P=mul(mul(x,y),zz)
 Delta=mul(mul(x^1,y^1),zz^1)
 ww=ch(mul(mul(P,y),iv(Delta)))
 def binc(e,b):return np.bincount(e.ravel(),b.real.ravel(),minlength=q)+1j*np.bincount(e.ravel(),b.imag.ravel(),minlength=q)
 wp=binc(P,ww)
 W=binc(iv(w),wt)
 print('check',m,np.max(abs(wp-W)),cls(wp@T[iv(k)]),'w1',cls(wp[1]))
 u=k[None,2:];p=k[1:,None]
 gc=ch(mul(mul(p,mul(u,u)),iv(mul(1^u,mul(u,u)^p))))
 phase=psi[mul(p,iv(mul(u,mul(u^1,u^1))))]
 W0=gc.sum(axis=1);W1=(gc*phase).sum(axis=1)
 assert max(abs(W0+W1-wp[1:]))<1e-5
 for name,V in zip(('W','W0','W1'),(wp[1:],W0,W1)):
  T1=T[iv(k[1:])]
  print('s '+name,'w1',cls(V[0]),'sum',cls(V[1:].sum()),'dot',cls(V[1:]@T1[1:]),'norm',round(abs(V[1:]@V[1:].conj())))
 if m==4:print(np.column_stack([k[1:],T[1:],T1,cls(W0),cls(W1),cls(wp[1:])]))
 return locals()
if __name__=='__main__':
 for m in (2,4,6,8,10):step(m)
