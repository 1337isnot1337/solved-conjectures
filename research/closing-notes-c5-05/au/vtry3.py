from vratio import *
import inspect
text=inspect.getsource(ratio2).replace('def ratio2','def var').split(' if degree==1')[0]
exec(text+'''
 k=n.sqrt((C*T-c*P)**2+Q*Q*(T*T-c*c))
 I=P*T-c*C; J=C-c*P*T
 a1=E/P
 a2=F*(1-D)
 V=D*Q/(P*S)
 a0=A/P
 a=c*E/P+(1-D)*F
 z=D*n.sinh(v)
 w=F+c*R
 # want a0²+((z-V*(R*F+c))_+/j)^2 ≤w²+j²S²
 return n.array([a0/w,(a-n.minimum(V*(R*F+c),z))/w, n.hypot(a0,n.maximum(z-V*(R*F+c),0)/j)/w, (a-A/(P+1))*P/(w*(P-c)),(a-A)/(w*(P-c)), (a+z-A)/(w*(P-c))])
''')
for b in [.001,.015,.05,.13,.22,.28,.3,.4,.48]:
  t,x,y=n.random.default_rng(1).uniform(-40,40,(3,50000))
  m=n.abs(x);d=n.abs(y);x=m+d;y=m-d
  V=var(b,t,x,y)
  print(b,n.round(n.max(V,axis=1),6))
