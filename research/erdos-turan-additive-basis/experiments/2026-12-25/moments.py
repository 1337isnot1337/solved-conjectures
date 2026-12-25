import sympy as s
x=s.symbols('x'); a=s.Rational(1,2)
# C(u/(u-1)) = sum (lambda)_n/(n!)^2 u^n = (1-u)^(-a) C(u)
P=[1]; pols=[]
for n in range(1,14):
 P.append(s.expand(P[-1]*(x+n*(n-1))/n**2))
 if n%2:
  q=sum((-1)**j*P[j]*s.rf(a+j,n-j)/s.factorial(n-j) for j in range(n+1))-P[n]
  q=s.Poly(q,x).monic().as_expr()
  for p in pols:q=s.expand(q-p*q.coeff(x,s.degree(p,x)))
  pols.append(q)
  if n<8:print(q)
print(s.solve(pols[1],x))
