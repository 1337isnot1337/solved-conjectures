from mom import *
for m in [4,6,8,10]:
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
 print(m,'klx A',np.gcd.reduce(A1), 'range',min(A1),max(A1),'R',np.gcd.reduce(R1),'S',np.gcd.reduce(S1),'B',np.gcd.reduce(B1))
 for t in range(min(12,n)) if m<=6 else [0,1,3,5]:
  print(t,corr[t],kl[t],kl[lg[1^a[t]]],psi[a[t]], 'A',A1[t]//q,R1[t]//q,S1[t]//q, 'B', B1[t]//(q*q*G),C1[t]//(q*q*G), 'H',round(2*H[lg[1^a[t]]].real))
