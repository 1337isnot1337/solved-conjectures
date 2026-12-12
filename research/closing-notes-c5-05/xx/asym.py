from sympy import *
t=symbols('t',positive=True)
H=lambda a:a*(2*a+1)/36
Q=lambda a:a/12
a=factor(1+2*t*(t-1)/3+2*t*H(t-1)+2*t*(t-1)*H(t-2))
b=factor(t/3+2*t*H(t-1))
c=H(t)
u=factor(b-a/t)
r=factor((a+2*t*u)*c/(b+u)**2)
x=factor(2*t*c/b)
p=factor(u/(b+u))
fa=factor(2*t*(t-1)/3+2*t*(3*H(t-1)+Q(t-1))+2*t*(t-1)*(2*H(t-2)+Q(t-2))+2*t*u)
fb=factor(2*t*(H(t-1)+Q(t-1)))
fc=Q(t)
e=factor(fa/(a+2*t*u)-2*fb/(b+u)+fc/c)
j=factor(1+2*p-t*e)
for name in ['a','b','c','u','r','x','p','fa','fb','fc','e','j']:
 v=globals()[name]
 print(name,v)
 if name in ['j','e','u']:
  print('shift',fraction(v)[0].subs(t,t+3).expand())
print('rSlack',factor((2*t+1)/(2*t+2)-r))
