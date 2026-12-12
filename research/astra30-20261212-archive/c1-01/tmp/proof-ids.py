import sympy as sym
d,h,z,t,a,b,f,e,s,w=sym.symbols("delta h z t a b d e s w")
p=sym.Rational(1,2)-t;u=z+(d+t)/2;g=(z+d-t)/2;v=u-z
A=1-a**2;B=1-f**2;R=A+b*b;V=B+e*e
A0=z+s*A;c=s*(1-a)*(1-b)
M=A*B-(1-a)*(1-b)*(1-f)*(1-e)
P=w*((A0-g)*(1-f*f)-g*e**2-c*(1-f)*(1-e))-A0*v-s*u*b**2-z*u-t**2
K=z*(s*A+w*B)+s*w*M
Z=sym.Rational(3,4)+h*h
repl={t:z*(h-sym.Rational(1,2))}
print("P",sym.expand((P-K+u*s*R+g*w*V+d*z).subs(repl)+Z*z*z))
print("B",sym.expand((p*z/2-t*t-u*z).subs(repl)-(sym.Rational(1,4)-d/2)*z+Z*z*z))
print("corner",sym.factor(P.subs({b:1,f:0,e:0,a:0})-(z+s)*(w-v)+p*z/2-(p*z/2-t*t-u*(z+s)-g*w)))
