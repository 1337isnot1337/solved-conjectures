import sympy as s
z,t,w,d=s.symbols('z t w d')
p=s.Rational(1,2)-t
u=z+(d+t)/2;g=(z+d-t)/2;v=u-z;T=p*z-2*t*t
P=s.expand(2*w*(2*u*z*w+g*(p/w+2*v)-T))
H=s.hessian(P,(z,t))
R=s.Matrix([[P.coeff(z,1).coeff(t,0)],[P.coeff(t,1).coeff(z,0)]])
Q=s.factor(2*H.det()*P.subs({z:0,t:0})-(R.T*H.adjugate()*R)[0])
for X in P,H,s.factor(H.det()),R,Q,s.factor(s.discriminant(Q,w)):print(X)
print(s.nroots(Q.subs(d,.0361227730386743)))
C=s.collect(s.discriminant(P,t),z)
print(C)
print(s.factor(C.coeff(z,1)))
print(s.factor(C.subs(z,0)))
print(s.factor(s.discriminant(Q/(-2*w),w)));print(s.factor((384*z**7+1744*z**6-832*z**5-86712*z**4+379016*z**3-697963*z**2+617212*z-215708).subs(z,s.Rational(3,2)-d)))
