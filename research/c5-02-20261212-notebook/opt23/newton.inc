 def newton(y,rounds=45):
  reg=1.e-6
  def hess(y):
   z=A@(x0+F@y)
   q=H.shape[0]
   z0=H[z[:q]<0].toarray()
   M=z0.T@z0
   for n,mats in pdata.items():
    r=q+len(mats)*n*n
    vals,V=np.linalg.eigh(z[q:r].reshape(-1,n,n))
    for a0,d0,V0 in zip(mats,vals,V):
     neg=np.nonzero(d0<0)[0]
     if len(neg)==0:continue
     coef=np.ones((len(neg),n))
     rest=np.nonzero(d0>=0)[0]
     coef[:,rest]=-2*d0[neg,None]/(d0[None,rest]-d0[neg,None])
     # n x (n*D) sparse
     A0=a0.reshape((n,n*D))
     Z=(V0[:,neg].T@A0).reshape(len(neg),n,D)
     Y=(V0.T@Z*np.sqrt(coef)[:,:,None]).reshape(-1,D)
     M+=Y.T@Y
    q=r
   return F.T@M@F
  for itx in range(rounds):
   f,g=grad(y,itx%5==0)
   f/=eps;g/=eps
   if f<1.e-27:break
   M=hess(y)
   for rs in range(12):
    d=la.solve(M+reg*np.eye(len(y)),-g,assume_a='pos')
    old=-g@d-.5*d@M@d
    fnew=grad(y+d)[0]/eps
    if fnew<f-.02*old:break
    reg*=6
   if itx%5==0:note('newton',itx,'%.3g'%reg,'%.3g'%((f-fnew)/max(old,1.e-40)))
   if fnew>=f:break
   y=y+d
   if fnew<f-.75*old:reg=max(1.e-16,reg/6)
  return y
 y=sol.x
 if sol.fun>eps*1.e-27 and j>0:y=newton(y)
 grad(y,True)
 return x0+F@y
