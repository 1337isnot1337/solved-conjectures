from sympy import *
l,v=symbols('l v')
C=Rational(3,125)
A=(1+1/v)*(Rational(107,250)-Rational(9,250)*l)-Rational(1,3)-2*C/(1+v)
B=4+1/v+2/(1+v)
f0=C*(l+2+2*v-l*v*v)-(A-C*v*B)**2
f1=(C*(l+2+v)*B-A*(l*v-1))*v*(v+1)
f1=cancel(f1)
print(factor(f1),factor(discriminant(f1,l)))
s=symbols('s')
ls=solve(A-C*v*B,l)[0]
for z in [A-C*v*B,f0.subs(l,1),-discriminant(f1,l),f1.subs(l,ls)]:
 print('value',factor(z));print('exp around 1',factor(z.subs(v,1+s)))
 print([round(float(z.subs(l,1).subs(v,y)),5)for y in (1,1.3,1.5,1.8,2,2.2,2.35,2.5,3)])

