from vratio import *
import inspect
text=inspect.getsource(ratio2).replace('def ratio2','def var').split(' if degree==1')[0]
exec(text+'''
 k=n.sqrt((C*T-c*P)**2+Q*Q*(T*T-c*c))
 I=P*T-c*C; J=C-c*P*T
 a1=E/P
 a2=F*(1-D)
 return n.array([N/k,K/k,F+c*R,F+a1, a1+a2, (N-a1*I)/k/F,(N+a2*J)/k/R, (N-F*(-J))/k/R])
''')
for b in [.001,.015,.05,.13,.22,.28,.3,.4,.48]:
  t,x,y=n.random.default_rng(1).uniform(-40,40,(3,70000))
  V=var(b,t,x,y)
  print(b, n.round([*(n.max(abs(V[0])/V[i]) for i in range(1,5)),*n.max(n.abs(V[5:]),axis=1)],6))
