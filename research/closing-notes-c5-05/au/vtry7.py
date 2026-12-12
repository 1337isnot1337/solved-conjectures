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
 l=n.abs(t)
 H0=n.hypot(n.cosh(l)-c*P,j*Q)
 Af=c/P;Bf=1-D
 Ar=E-D*Q/S;Br=c*E/P
 D0=(1-c**2/P**2)*P/(P+Q)
 L=n.cosh(l);I=n.sinh(l)
 return n.array([(Af-L+D0*n.exp(l))/H0, (Ar-Br*L+Af-L+D0*n.exp(l))/H0/(1+c*R), (Ar-Br*L+Af-Bf*L+D*n.sinh(l))/H0/(1+c*R), (-Af+L-D0*n.exp(l))/H0,(-Af+(1-D)*L-D*n.sinh(l))/H0,(-Af+(1-D)*L-D*n.sinh(l)-Ar+Br*L)/H0/(1+c*R)])
''')
for b in [.001,.015,.05,.13,.22,.28,.3,.4,.48]:
  t,x,y=n.random.default_rng(1).uniform(-60,60,(3,40000))
  m=n.abs(x);d=n.abs(y);x=m+d;y=m-d
  V=var(b,t,x,y)
  print(b,n.round(n.nanmax(V,axis=1),6))
