from post import *
for j,x in enumerate(np.loadtxt('post2')):
 u=x[:6];p=params(u)
 al0,al1,bmin,Bmin,LW,HW=x[6:]
 print('row',j,'H',p['H'],flush=True)
 for high in ([0] if LW else [1,2]):
  eq,ub,_=fresh(p,1,al0-.000001,al1+.000001,Bmin-.000001,high)
  ar={k:np.atleast_2d(v) for k,v in eq.items()};ar.update({'-'+k:-np.atleast_2d(v) for k,v in eq.items()})
  ar.update({k:np.atleast_2d(v) for k,v in ub.items()})
  names=[k+':'+str(i)for k,v in ar.items()for i in range(len(v))]
  X=np.vstack(list(ar.values()));y=fast_ray(X,55.)
  if y is None:print("nocert",flush=True);continue
  print('min',round((y@X).min(),7),'terms',sum(y>0),flush=True)
  print(' '.join(n+':'+str(round(z,4)) for z,n in sorted(zip(y,names),reverse=True) if z>.001),flush=True)
