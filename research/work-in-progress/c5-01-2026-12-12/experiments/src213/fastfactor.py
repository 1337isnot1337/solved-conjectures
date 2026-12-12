import sympy as s
x,y,t=s.symbols('x y t')
D=(1+x)*(1+y);E=(1+t*x)*(1+t*y);X=(1+x)*(1+t*x);Y=(1+y)*(1+t*y)
K=x**3*Y+y**3*X
M0=(t*x*y+x*y+x+y)*(2*t*x*x*y*y+t*x*x*y+t*x*y*y+x*x*y+x*x+x*y*y+y*y)
M1=(x+y)*D*E*K
L=s.factor((1+t)*M1+M0*(x+y)*(t**2*D+E/t))
v12=(x+t*y)*(1+x)*(1+t*y);v21=(t*x+y)*(1+y)*(1+t*x)
P=(y-t*x)*(1+x)*(1+t*y)+(x-t*y)*(1+t*x)*(1+y)
print('P',s.factor(P),'L',L,flush=True)
V=(v12+v21)*(L*t)-(1+t)*M1*(x+y)*(t**3*D+E)-4*M0*t**2*(x+y)**2*D*E
print("coef",s.factor(V/((t*L)*P**2)),flush=True)
