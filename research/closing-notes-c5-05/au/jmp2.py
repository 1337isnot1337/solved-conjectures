import sympy as sym
A,B,e,s,h,X=sym.symbols('A B e s h X')
def f(U,V):return (-s*U+h*V)/(U-V)*(U-X)*(V-1)
g=sym.factor((f(A*e,B*e)-f(A*e,B/e)-f(A/e,B*e)+f(A/e,B/e))/(A*B*(e-1/e)**2))
print(g)
for y in [X,s,h]:print(y,sym.collect(g,y))
