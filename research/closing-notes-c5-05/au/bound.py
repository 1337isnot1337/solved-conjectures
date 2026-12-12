from jumpnum import *
for b in [.001,.06,.18,.31,.4,.49]:
 g=1-b;θ=np.pi*b;e=np.exp(1j*θ);c=e.real;j=e.imag
 s,M=get(b,1,.2,130);p=s**b;S=s**g
 z=(p-S+(s-1)*c)/((1+s)*j)
 d=np.log(s[:,None]/s[None,:])
 with np.errstate(divide='ignore',invalid='ignore'):
  R=1/np.tanh(b*d/2);L=1/np.tanh(g*d/2);rho=(S[:,None]-S[None,:])/(p[:,None]-p[None,:])
  K=R*(R+L)*j*j/(c*c+R*R*j*j)
 np.fill_diagonal(K,1/g);np.fill_diagonal(rho,g/b*S/p)
 h=z[:,None]*z[None,:]-(2/K-1)+(z[:,None]-z[None,:])*c/j/R
 Y=-j*(1+s)/np.abs(S+e)**2;W=(1+s)*S*j/np.abs(S+e)**2
 ref=Y*np.sqrt(s/(1+s)/W)
 alt=np.outer(ref,ref)*rho*K*.5/np.pi*.2
 assert np.max(abs(alt*h-M))<1.e-6
 ratio=h/np.hypot(1,z[:,None])/np.hypot(1,z[None,:])
 bound=np.max(alt.sum(axis=0)*(1+z*z))
 print(b,ratio.min(),ratio.max(),bound, (alt.sum(axis=0)*(1+z*z))[::42])
