from sympy import *
C,r,x,L,y,d=symbols('C r x L y delta')
B=(C+1)/(2*C+3)
for mu in [1,7*C/2]:
 P=2*x*x*(C+1)+B*(3*C*(1-x)-2*mu*(C+x))
 print(factor(discriminant(P,x)))
a,c=symbols('a c')
U=2+1/L;V=1+2/L;F=2+(y-1)/L;W=7*(L-1)
print(factor(L**2*(4*U*W-V**2-2*(W*F**2+U-V*F))))
print(expand((L**2*(4*U*W-V**2-2*(W*F**2+U-V*F))).subs({y:Rational(3,2)-d,L:L+Rational(9,2)})).simplify())
