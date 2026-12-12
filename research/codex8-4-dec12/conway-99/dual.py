from fractions import Fraction as F
def w(t,L=120):
 g=252-11*(99-t)//4
 h=(t*t-14*t-99)//2
 u=(2064*L-63360)*(t==27)-2*max(0,g*g-144)
 return [1,t,h,t*h,h*h,u]
for L in (120,110,100,105):
 T=[w(t,L) for t in (27,19,3,-5,-13)]
 for i in range(5):
  T[i]=[F(v,T[i][i])for v in T[i]]
  for j in range(5):
   if j!=i:T[j]=[v-k*T[j][i] for v,k in zip(T[j],T[i])]
 c=[r[-1]for r in T]
 def value(t):return sum(a*b for a,b in zip(c,w(t,L)))
 print(L,[str(a) for a in c],w(11,L)[-1]-value(11),2048*(c[0]+14472*c[4])-value(99)-1032*L*L, 'grid bound',float(120+(2048*(c[0]+14472*c[4])-value(99)-1032*L*L)/(18*2048*c[4])))
