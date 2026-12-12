import sympy as S
A,B,C,t=S.symbols('A B C t')
G=S.Matrix([[A,B],[B,C]])
def h(M):return S.Matrix([-M[1,1],-M[1,1]-2*M[0,1]])
for d in (1,-1):
 U=S.Matrix([[1-t*t,-2*t*d],[2*t,(1-t*t)*d]])/(1+t*t)
 a=(U*h(G)-h(U*G*U.T)).jacobian([A,B,C]);b=a[0,:].cross(a[1,:])
 print(d,b.applyfunc(S.factor))
 k=S.gcd_list([S.factor(x) for x in b])
 x,y,z=[S.factor(j/k) for j in b]
 print(x,y,z,S.factor(x*z-y*y))
