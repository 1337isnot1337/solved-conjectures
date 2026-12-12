from scipy.optimize import linprog
import numpy as np
E=[(i,(i+1)%12) for i in range(12)]+[(i,i+6) for i in (0,2,4)]
N=np.array([[int(j in e) for e in E] for j in range(12)])
A=N@N.T;A-=np.diag(np.diag(A));S=np.minimum(1,A@A)
Q=np.array([[int(i in (1,3,6,9,11)) for i in range(12)],[int(i in (0,2,10,5)) for i in range(12)],[int(i in (0,9,2,4)) for i in range(12)]])
Z=[np.roll(Q[i%2:].sum(0) if i%2 else Q[0],2*(i//2)) for i in range(12)]
B=np.r_[S,A]@N; b=np.ones(len(B))
for i,j in [(0,None),(0,1),(0,6),(1,None)]:
 c=Z[i]+(Z[j] if j!=None else 0)
 r=linprog(-c@N,B,b,bounds=(0,None))
 print(i,j,-r.fun,N@r.x)
print('total',-linprog(-N.sum(0),B,b,bounds=(0,None)).fun)

S2=A@A-np.diag(np.diag(A@A))
Y=35/16
B2=np.r_[B,[-N.sum(0)]];b2=np.r_[b,-Y]
for i in [0,1]:
 for c in [A[i],Z[i],N[:,i]]:
  r=linprog(-c@N,B2,b2,bounds=(0,None))
  print(i,-r.fun,(N@r.x).round(2))
for i,j in [(0,1),(0,6)]:
 r=linprog(-(A[i]+A[j])@N,B2,b2,bounds=(0,None))
 print('edge',i,j,-r.fun,(N@r.x).round(2))
c=1.
for st in range(7):
 B2=np.r_[S2+np.eye(12)/c,-np.ones((1,12))]@N; b2=np.r_[np.ones(12),-Y]
 d=0
 for i in [0,1]:
  r=linprog(-A[i]@N,B2,b2,bounds=(0,None))
  if r.fun==None:print(st,'empty');quit()
  print(st,i,c,-r.fun,[(j,round(-v,5)) for j,v in enumerate(r.ineqlin.marginals) if v<-1e-7])
  d=max(d,-r.fun)
 c=d
