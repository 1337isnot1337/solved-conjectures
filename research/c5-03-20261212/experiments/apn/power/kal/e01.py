from lc import *
def calc(m):
 d=generate(m)
 n=d['n'];q=n+1;a=d['a'];lg=d['lg'];G=d['G'];psi=d['psi'];chi=d['chi'];mul=d['mul'];iv=d['iv'];ch=d['ch']
 # enumerate p,v,w and turn into correlation by c
 r=np.arange(q)
 p=r[:,None];v=r[None,:]
 H=p^v^1; A=v^mul(p,p); pv=mul(p,v)
 D0=np.zeros(n,complex);D1=D0.copy()
 tab=np.zeros(q,complex);m1=np.zeros((q,q),complex)
 for i,w in enumerate(a):
  B=w^pv; sg=(B!=0)*psi[mul(A,mul(mul(A,A),iv(mul(B,B))))]
  t=p^1; u=mul(t,t)
  tab+=np.bincount(mul(H,iv(w)).ravel(),weights=sg.ravel(),minlength=q)*chi[i]
  m1+=np.bincount((mul(H,iv(w))*q+mul(u,iv(w))).ravel(),weights=sg.ravel(),minlength=q*q).reshape(q,q)*chi[i]
 # real part symmetric; rerun complex version instead?
 return locals()
if __name__=='__main__':
 for m in [2,4,6]:
  d=calc(m)
  globals().update(d)
  X=m1.sum(axis=1); mat=ch(a[:,None]^r[None,:]);sign=(r[None,:]!=0)*psi[mul(a[:,None],iv(r[None,:]))]
  S0=mat@X;S1=np.einsum('ij,jk,ik->i',mat,m1,sign)
  E=d['es'];R=d['root'];L=d['L'];N=d['corr']+q
  assert np.max(np.abs(E-S0+S1))<0.1
  def pair(z):return (int(round(z.real+z.imag/3**0.5)),int(round(2*z.imag/3**0.5)))
  print('q',q,'dot0,1',pair(S0@N),pair(S1@N),'sum0,1',pair(sum(S0)),pair(sum(S1)))
  for i in range(min(6,n)):
   print(i,pair(E[i]),pair(R[i]),pair(S0[i]),pair(S1[i]),pair(S0[i]+R[i]))
