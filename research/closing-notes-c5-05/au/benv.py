from jumpnum import *
def envelope(x):
 d=x[:,None]-x
 return 2*np.sinh(d/2)/(d+np.diag(np.ones_like(x)))/(d*d+4*np.pi*np.pi)*np.outer(np.hypot(x,np.pi)/(2*np.cosh(x/2)),np.hypot(x,np.pi)/np.cosh(x/2)) +np.diag(.125/np.cosh(x/2)**2*(x*x/np.pi**2+1))
for b in [.001,.02,.06,.12,.18,.26,.31,.4,.49]:
 g=1-b;step=.15
 s,M=get(b,1,step,155);x=np.log(s)
 for a in [1,g,1-2*b]:
  r=abs(M)/(a*step*envelope(x*a))
  i,j=np.unravel_index(r.argmax(),M.shape)
  print('%.3f/%.3f=%.5f (%.3f,%.3f)'%(b,a,r.max(),x[i],x[j]),end='; ')
 print()
