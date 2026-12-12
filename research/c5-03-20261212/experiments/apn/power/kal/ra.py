from lc import *
def rd(m):
 d=generate(m);n=d["n"];q=n+1;G=d["G"];a=d["a"];lg=d["lg"];mul=d["mul"];iv=d["iv"];ch=d["ch"];psi=d["psi"];es=d["es"];root=d["root"];L=d["L"]
 FF=(-2*G-root-es)/G;FF[0]=0
 Ah=d['corr']-1;Ah[0]=0
 T=Ah[lg[mul(a,iv(a^1))]];T[0]=-1
 X=mul(a,iv(a^1));Fac=FF[lg[X]]
 JF=FF-G*ch(X).conj()*Ah[lg[a^1]]
 D=FF*G+G-1-root
 def cls(x):return np.stack([(x.real+x.imag/3**0.5).round().astype('i8'),(2*x.imag/3**0.5).round().astype('i8')],axis=-1)
 # b=1/(1+h), t=c/(h+c), t/(1+t)=c*b/(1+b) 
 z=a[None,1:];b=X[:,None]
 U=psi[mul(b,mul(z,mul(mul(z,iv(z^1)),mul(z,iv(z^1)))))]*ch(z).conj().astype(complex)
 V=psi[mul(b,z)]*ch(b).astype(complex)
 # b,t=0 (correspond to a=1) removed
 U[0]=0;V[0]=0
 cv=np.fft.ifft((np.fft.fft(U,axis=0)[-np.arange(n)]*np.fft.fft(V,axis=0)).sum(axis=1))
 Z=G*cv-D
 print('m',m,'norm',np.linalg.norm(cv)**2,'err',np.unique(cls(Z)[1:],axis=0)[:14],flush=True)
 if q<=16:print('table',np.column_stack([a,cls(cv),cls(D),cls(JF),cls(-root-G),cls(Z)]))
 print('dot',sum(cv).round(2), (cv@Ah).round(2), 'cv1',cv[0].round(2))
 return locals()
if __name__=='__main__':
 for m in [2,4,6,8,10]:rd(m)
