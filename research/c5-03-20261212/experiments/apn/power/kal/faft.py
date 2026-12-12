from lc import *
def go(m):
 d=generate(m)
 n=d["n"];q=n+1;G=d["G"];a=d["a"];lg=d["lg"];mul=d["mul"];iv=d["iv"];ch=d["ch"];psi=d["psi"];es=d["es"];root=d["root"];L=d["L"]
 FF=(-2*G-root-es)/G;FF[0]=0
 Ah=d['corr']-1;Ah[0]=0
 T=Ah[lg[mul(a,iv(a^1))]];T[0]=-1
 X=mul(a,iv(a^1));Fac=FF[lg[X]]
 def stat(f):
  return [int(round(f.real.sum())),int(round(f.imag.sum())),int(round((f@f).real)),int(round((abs(f)**2).sum()))]
 def twists(ff):return np.reshape(np.round([np.sum(ff*ch(a)**i*ch(a^1)**j).real for i in range(3) for j in range(3)]).astype('i8'),(3,3))
 def cls(x):return ((x.real+x.imag/3**0.5).round()).astype('i8'),(2*x.imag/3**0.5).round().astype('i8')
 def tab(x):
  l,k=cls(x);print(np.column_stack((a,FF,Fac,Ah,T,l,k))[:7])
 def test(x):
  l,k=cls(x);return [np.gcd.reduce(np.concatenate((l,k))),np.gcd.reduce(np.concatenate((l-l[0],k-k[0]))),max(abs(x)).round(2)]
 print('m',m,'g',G,'F',stat(FF))
 print(twists(FF))
 print(' A extra',twists(FF*Ah))
 print(' T shifted',twists(FF*T))
 print(' T 1/x',twists(Fac*T[-np.arange(n)]))
 J=ch(a^1)
 def cv(u,v):
  return np.fft.ifft(np.fft.fft(u)*np.fft.fft(v))
 def cyc(t):return t[-np.arange(n)]
 for i in range(3):
  f=Fac*ch(a)**i
  fu=np.fft.fft(f)
  if m<=6:print('X M abs',i,np.unique((abs(fu)**2).round().astype('i8'))[:8])
  if m>=6:
   for t in [T,J,J.conj()]:print(i,'M',test(cv(t,f)),'MC',test(cv(cyc(t),f)))
 return locals()
if __name__=='__main__':
 for m in [2,4,6,8,10]:d=go(m)
