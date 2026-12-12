from lc import *
def forms(m):
 d=generate(m)
 n=d["n"];q=n+1;G=d["G"];a=d["a"];lg=d["lg"];mul=d["mul"];iv=d["iv"];ch=d["ch"];psi=d["psi"];es=d["es"];root=d["root"];L=d["L"]
 r=np.arange(q)
 sq=lambda s:mul(s,s)
 cb=lambda s:mul(s,sq(s))
 v=mul(r,iv(r^1))
 y=sq(r);V=sq(v);h=sq(r)^r
 t=r[None,:];B=t[0,1:][None,:]
 W=sq(t)^t^h[:,None]
 D0=(ch(mul(iv(t),W))*psi[iv(mul(t,W))]).sum(axis=1)
 Z=mul(v,cb(v^1))
 D1=psi[v]*(ch(B).conj()*psi[B^mul(Z[:,None],iv(B))]).sum(axis=1)
 D2=psi[v]*(psi[t^mul(cb(t),iv(Z[:,None]))]).sum(axis=1)
 f=D0*ch(r^1).conj()-D1
 if q<=256:
  beta=V[:,None];z=mul(B,iv((1^beta)));ss=mul(r[None,:],sq(r[None,:])^beta);sr=mul(ss,iv(t^1))
  Ry=np.array([np.bincount(w,minlength=q)[1:]-1 for w in sr])
  exact=(Ry*psi[beta^B^mul(Z[:,None],iv(B))]*ch(B).conj()).sum(axis=1)
  if q<=16:print('comparison',np.column_stack((r,v,exact,f,D0,D1,D2,ch(Z)*D2)).round(2))
  assert max(abs((exact-f)[2:]))<0.01
 X=mul(a,iv(a^1))
 # R+S0=−g−1, F= S1/g+(1−g)/g
 F=(-2*G-root-es)/G
 J=(ch(X)[:,None]*ch(X[:,None]^y[None,:]).conj())
 D=J@f
 if q<=16:print('F-D',np.column_stack([a,X,F,D,F-D]).round(2))
 # split f
 F0=J@(D0*ch(r^1).conj());F1=J@D1
 A=d['corr']-1
 return locals()
def pair(z):
 return np.array([round(z.real+z.imag/3**0.5),round(2*z.imag/3**0.5)])
if __name__=='__main__':
 for m in [2,4,6,8,10]:
  R=forms(m);globals().update({k:R[k] for k in ['q','G','f','D','F0','F1','F','A','D0','D1','D2','Z','ch','h','v','r']})
  print('q',q,'f0',pair(f[0]),'D',max(abs((F-D)[1:])),'D1',max(abs((D1-ch(Z)*D2)[2:])),'D0[0]',pair(D0[0]),'D1[0]',pair(D1[0]),flush=True)
  for name,Y in zip(['F','F0','F1'],[F,F0,F1]):print(name,pair(Y[1:].sum()),pair(Y[1:]@A[1:]),'norm',round(abs(Y[1:]).dot(abs(Y[1:]))))
