import sympy as s
x,y,t,k=s.symbols("x y t k")
X=(1+x)*(1+t*x);Y=(1+y)*(1+t*y)
A=x/X/y**2;B=y/Y/x**2
a=s.factor(B/(A+B));b=1-a
M=s.factor(A*B/(A+B)+(1-x*y*t)/((x+y)*X*Y))
print("M",M,flush=True)
v1=(1+x)*(1+y)*(x+y)
v2=(1+t*x)*(1+t*y)*(x+y)/t
v12=(x+t*y)*(1+x)*(1+t*y)
v21=(t*x+y)*(1+t*x)*(1+y)
P=s.Matrix([a,b]);Q=s.Matrix([b,a]);E=s.Matrix([1,-1])
N=s.diag(v12,v21)-(1+t)/(A+B)*E*E.T-t**2*v1*P*P.T-v2*Q*Q.T
for i in [0,1,3]: print('N',i,s.factor(N[i]),flush=True)
R=t**2*v1*P-v2*Q
d=(1+t)/M+v1+t**2*v2
for i in [0,1,3]: print('W',i,s.factor(N[i]+(R*R.T)[i]/d),flush=True)
