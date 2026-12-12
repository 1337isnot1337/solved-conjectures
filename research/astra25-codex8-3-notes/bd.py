import sympy as S
X,Y,k,l=S.symbols("x y k l")
x,y=X,Y
n=x+y
u=n/(x*y); v=(n+2)/((x+1)*(y+1)); a=v/u
uu=n/((x+1)*(y-1)); vv=(n+2)/((x+2)*y); aa=vv/uu
f=S.Rational(5,8)
lo=(v+1/(y*(y+1)))*(1-f*v)-a*v
up=a-(1-u)*(n-1)/(n-2)
d=4*(aa*(1+u*f)*(1+uu*f)-1-2/(n-2))-(aa/a-1)*x*(x+1)*u*(n-1)/(n-2)
for name,expr,param in [('low',lo,[(1+k,2+2*k+l),(1+k+l,1+2*k+l),(2+k+l,2+2*k+l),(2+k,4+2*k+l),(1,2+l)]),('up',up,[(1+k,1+k+l)]),('diff',d,[(3+k,5+k+l)])]:
 num,den=S.fraction(S.cancel(expr))
 print(name,S.factor(den),S.factor(num),flush=True)
 for p,q in param:
    h=S.Poly(num.subs({X:p,Y:q}),k,l)
    print(p,q,len(h.terms()),min(h.coeffs()),[(i,v) for i,v in h.terms() if v<0][:12],flush=True)
