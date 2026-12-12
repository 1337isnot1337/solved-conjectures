import sympy as f
p,q,d,h,a,b,c,t=f.symbols('p q d h a b c t')
e=f.symbols('e')
def part(n):return -(t-n)*(d-h+(a-b)*n)/(p*p-2*p*c*n+n*n)
L=f.cancel((part(q*e)-part(q/e))/(q*e-q/e))
N,D=f.fraction(L)
def red(x):return f.rem(x,e**2-2*c*e+1,e)
guess=((p+q-2*c*t)*(h-d)+(t*(p+q)-2*c*p*q)*(a-b))/((p-q)*(p*p+q*q+2*p*q*(1-2*c*c)))
print(f.factor(f.cancel(red(N)/red(D))/guess))
