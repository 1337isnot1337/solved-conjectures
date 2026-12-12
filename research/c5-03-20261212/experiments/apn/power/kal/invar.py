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

 z=(A1//q-1)//q;w=R1//(q*q)
 y=(2*z-w);ii=np.arange(n);t=lg[1^a]
 print('m',m,'means',y.sum(),w.sum(),np.dot(y,corr),'C total',corr.sum(),'test C2',np.dot(corr,corr))
 def compare(f):
  p=f[1:]
  return [int(np.sum(corr[1:]==corr[p])),int(np.sum(y[1:]==y[p])),int(np.sum(y[1:]==-y[p])),int(np.sum(w[1:]==w[p]))]
 for f in [(-ii)%n,t,(-t)%n,(ii-t)%n,(t-ii)%n]:print(compare(f),end=" ")
 print()
 print('mat',[(int(corr[t]),int(corr[-t]),int(y[t]),int(y[-t]),int(w[t]),int(w[-t])) for t in range(1,min(7,n))])
 if m==8:break
