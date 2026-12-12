from vratio import *
import inspect
text=inspect.getsource(ratio2).replace('def ratio2','def var').split(' if degree==1')[0]
exec(text+'''
 k=n.sqrt((C*T-c*P)**2+Q*Q*(T*T-c*c))
 I=P*T-c*C; J=C-c*P*T
 a1=E/P
 a2=F*(1-D)
 a0=(a1*I-D*Q/S*T)/k/R
 a=(c*T/P-(1-D)*C)/k
 f=D*n.sinh(u-t)/k
 # want F*a+sqrt(F²-1)*f+R*a0<=F+cR
 def prop(z,w):return n.sqrt(n.maximum(0,(1-z)**2-n.maximum(0,w)**2))
 return n.array([a0,a,a+f, n.maximum(a,a+f), n.minimum(a,a+f), R*(a0-c)-prop(a,f),R*(-a0-c)-prop(-a,-f)])
''')
for b in [.001,.015,.05,.13,.22,.28,.3,.4,.48]:
  t,x,y=n.random.default_rng(1).uniform(-20,20,(3,140000))
  m=n.abs(x);d=n.abs(y);x=m+d;y=m-d
  V=var(b,t,x,y)
  print(b,n.round(n.min(V,axis=1)[:5],6),n.round(n.max(V,axis=1),6))
