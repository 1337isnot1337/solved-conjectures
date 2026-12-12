from fractions import Fraction as F
def calc(x,y,t):
 X=(1+x)*(1+t*x);Y=(1+y)*(1+t*y)
 A=x/X/y**2;B=y/Y/x**2
 a=B/(A+B);b=1-a
 M=A*B/(A+B)+(1-x*y*t)/((x+y)*X*Y)
 v1=(1+x)*(1+y)*(x+y)
 v2=(1+t*x)*(1+t*y)*(x+y)/t
 v12=(x+t*y)*(1+x)*(1+t*y)
 v21=(t*x+y)*(1+t*x)*(1+y)
 d=(1+t)/M+t**2*v1+v2
 def w(i,j):
  p=(a,b);q=(b,a);e=(1,-1)
  f=(v12,v21)[i]*(i==j)-(1+t)/(A+B)*e[i]*e[j]-t*t*v1*p[i]*p[j]-v2*q[i]*q[j]+(t*t*v1*p[i]-v2*q[i])*(t*t*v1*p[j]-v2*q[j])/d
  return f
 vals=[w(0,0),w(0,1),w(1,1)]
 print(x,y,t,*vals,vals[0]*vals[2]-vals[1]**2)
for x,y,t in [(1,1,F(1,2)),(1,2,F(1,2)),(2,3,F(1,4)),(7,10,F(3,5))]:calc(F(x),F(y),t)
