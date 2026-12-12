from mom import *
def generate(m):
 d=data(m);n=d['n'];q=n+1;kl=d['kl'];a=d['a'];lg=d['lg'];psi=d['psi'];X=d['X'];Y=d['Y'];dist=d['dist'];mul=d['mul']
 chi=np.exp(2j*np.pi/3*np.arange(n));ch=lambda x: (x!=0)*chi[lg[x]]
 iv=lambda x: (x!=0)*a[-lg[x]]
 kt=kl**3-3*q*kl
 K=np.fft.ifft(np.fft.fft(kt).conj()*np.fft.fft(kl)).real.round().astype('i8')
 corr=(K+1)//(q*q)
 G=(-1)**(m//2+1)*(2**(m//2))
 A,R,S=dist(X**5-5*X**3*Y+5*X*Y**2)
 def klx(A):return np.fft.ifft(np.fft.fft(A).conj()*np.fft.fft(kl)).real.round().astype('i8')
 A1=(klx(A)+A.sum());R1=(klx(R)+R.sum());S1=(klx(S)+S.sum())
 L=q-G*((A1//q-1)//q+chi[1]*(R1//(q*q)))
 z=a[:,None];t=iv(a)
 root=-q*ch(mul(mul(mul(z,z^1),t^1),iv(z^t))).sum(axis=0) -G
 es=L+root
 # Direct count using two forms of Frobenius class numbers
 if q<=64:
  p=np.arange(q)[:,None,None];b=np.arange(1,q)[None,:,None];v=np.arange(q)[None,None,:];T=1^p
  w=mul(b,1)
  for j,c in enumerate(a):
   if j>10 and q>16:break
   w=mul(b,int(iv(c)))
   P=v^mul(p,p)
   B=w^mul(p,v)
   d2=(1-(T!=0)*psi[mul(b,iv(mul(T,T)))])
   sg=(B!=0)*psi[mul(P,mul(mul(P,P),iv(mul(B,B))))]
   val=(sg*d2*ch(v^b^T)).sum()
   assert abs(val-es[j])<1e-6, (m,j,val,es[j])
 assert abs(np.dot(L,corr+q)+G*q*q)<1e-4
 U=mul(a,iv(a^1))
 V=mul(mul(U,U),mul(U,U^1))
 assert np.all(1+psi[U[1:]]*kl[lg[V[1:]]]==corr[1:])
 return locals()
if __name__=='__main__':
 for m in [2,4,6,8]:
  d=generate(m);globals().update({k:d[k] for k in ['q','n','G','corr','L','root','es','chi']})
  def pair(z):return (round(z.real+z.imag/3**0.5),round(2*z.imag/3**0.5))
  print('q',q,'dot', np.dot(corr+q,root).round(4),np.dot(corr+q,es).round(3),'es0',es[0])
  for j in range(min(n,6)):print(j,corr[j],pair(L[j]),pair(root[j]),pair(es[j]))
