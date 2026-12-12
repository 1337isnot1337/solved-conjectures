import sympy as s
u,U,v,V,z,w,t=s.symbols('u U v V z w t',real=True)
def f(u,v):return ((t-v)*(1+z)*u/(z+u)+(u-t)*(1+w)*v/(w+v))/(u-v)
g=s.factor((f(u,v)-f(U,v)-f(u,V)+f(U,V))/(u-U)/(v-V))
print(s.factor(g))
