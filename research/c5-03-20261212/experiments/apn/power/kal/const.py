from mom import *
for m in [2,4,6,8,10]:
 d=data(m);n=d['n'];q=n+1;kl=d['kl'];a=d['a'];lg=d['lg'];psi=d['psi'];X=d['X'];Y=d['Y'];dist=d['dist']
 chi=np.exp(2j*np.pi/3*np.arange(n));F=chi[lg[1^a]].conj();F[0]=0
 H=np.fft.ifft(np.fft.fft(F)**2)*chi
 kt=kl**3-3*q*kl
 K=np.fft.ifft(np.fft.fft(kt).conj()*np.fft.fft(kl)).real.round().astype('i8')
 corr=(K+1)//(q*q)
 G=(-1)**(m//2+1)*(2**(m//2))
 A,R,S=dist(X**5-5*X**3*Y+5*X*Y**2)
 def klx(A):return np.fft.ifft(np.fft.fft(A).conj()*np.fft.fft(kl)).real.round().astype('i8')
 B,C,T=dist(X**3*Y)
 A1=(klx(A)+A.sum());R1=(klx(R)+R.sum());S1=(klx(S)+S.sum())
 B1=(klx(B)+B.sum());C1=(klx(C)+C.sum())

 z=(A1//q-1)//q;w=R1//(q*q);y=2*z-w
 for j in (3,5,7,11,17):
  if n%j: continue
  t=n//j
  print("root",j,m,"xy",int(z[t]),int(w[t]),'real',int(y[t]),'cubic',int(corr[t]),'B1',int(B1[t]//(q*q*G)),int(C1[t]//(q*q*G)),flush=True)
