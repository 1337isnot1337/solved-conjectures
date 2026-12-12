from cubic import *
def feat(v):
 # v centered final dim6
 a,b=v[...,:3],v[...,3:];t=a.sum(-1)
 F=np.prod(b,axis=-1)
 G=sum(a[...,i-1]*a[...,i-2]*b[...,i]for i in range(3))/3
 H=(-t*(a*b).sum(-1)-(a*b*b).sum(-1))/6
 A=(a*a).sum(-1)-t*t/3;B=(b*b).sum(-1)-t*t/3;C=(a*b).sum(-1)+t*t/3
 return np.stack([F,G,H,-t*t,-A,-B,-C],axis=-1)
if __name__=='__main__':
 y=rng.normal(size=(15000,6));y-=y.mean(1,keepdims=True);y*=np.sqrt(3/(y*y).sum(1))[:,None]
 M=feat(y)
 c=[0.,0.,0.,9.,12.,12.,0.]
 E=np.zeros((1,7));E[0,:3]=1
 for k in range(9):
  r=op.linprog(c,A_ub=M,b_ub=np.zeros(len(M)),A_eq=E,b_eq=[1.],bounds=(None,None),method='highs',options={'presolve':True})
  print(k,r.fun,r.x.round(6),flush=True)
  def neg(x):
   z=x-x.mean()
   return -feat(z*np.sqrt(3/(z@z)))@r.x
  T=[]
  for x in y[np.argsort(-(M[:len(y)]@r.x))[:40]]:
   s=op.minimize(neg,x,tol=1.e-8)
   z=s.x-s.x.mean();T.append(z*np.sqrt(3/(z@z)))
  print('bad',-neg(T[0]),T[0].round(4),flush=True)
  M=np.vstack((M,feat(np.array(T))))
