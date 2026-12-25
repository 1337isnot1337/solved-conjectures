import sympy as s
x,y,t,c=s.symbols('x y t c')
h=s.Rational(1,2)
def E(p):
 p=s.expand(p.subs({x:x+h,y:y+h}))
 return s.factor(sum(a*s.factorial(k)*x**i*y**j for (i,j,k),a in s.Poly(p,x,y,t).terms() if i%2==j%2==0))
L=h*h+(x+y)*t*h-x*y*t*t
D=h-(x+y)*t*h
H=(x-y)*t*h
def Q(p):return E(p*p.subs({x:1-x,y:1-y}))
for p in [L,D,L+c*D,H,L+c*H**2,L-D+c*H**2]: print(p,Q(p))
u,v=s.symbols('u v')
poly=s.expand(Q(L+c*D)).subs({x*x:h*h-u,y*y:h*h-v}).expand()
print('q',poly)
print('avg',poly.subs({u:s.Rational(1,8),v:s.Rational(1,8)}))
