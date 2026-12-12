from sympy import *
L,d,C,R=symbols('L d C R',positive=True)
Y=Rational(3,2)-d
f0=(6-4*Y)*L-(Y-1)**2
for W in [4*(L-1)**2/L,4*(L-1)*(2*L-3)/L, 4*(L-1)**2*(L+1)/(L**2+2),2*(L-1)**2*4/(L+2),2*(L-1)**2*6/(L+4)]:
 K=cancel(2*W*f0-L**2+2*Y*L+4*(Y-2))
 print(W,Poly(expand(K.as_numer_denom()[0].subs(d,Rational(36,1000)).subs(L,L+2)),L).all_coeffs())
 # μ(C)
 mu=cancel((W/(2*(L-1)**2)).subs(L,1+1/C))
 x=symbols('x')
 Q=cancel(2*(C+1)*x*x+6*C*(1-x)-2*mu*(C+x))
 print(mu, factor(discriminant(Q.as_numer_denom()[0],x)))
