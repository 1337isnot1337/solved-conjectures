from math import sqrt,pi,sin,cos,acos
from scipy.integrate import quad
def calc(s,d):
 def Q(f,t,points=[]):
  return quad(f,0,t,epsabs=2e-8,epsrel=1e-8,points=[x for x in points if 0<x<t],limit=200)[0]
 def conf(phi):
  v=cos(phi)
  L,H=sorted([2*s-d*v,2+d*v])
  def f(t):
   R=sqrt(d*d+(L*L-d*d)*sin(t)**2)
   G=(L*L-d*d)*cos(t)**2/(L+R)
   return sqrt((L+R)/((H-L+G)*(2*s+R+d*v)*(2+R-d*v)))/R
  return Q(f,pi/2)
 def direct(phi):
  c=cos(phi)
  p=d*c+sqrt(s*s-d*d*sin(phi)**2)
  n=2*d*c-p
  L,H=sorted([1,p])
  def f(t):
   R=L*sin(t)
   G=L*cos(t)**2/(1+sin(t))
   return sqrt((L+R)/((H-L+G)*(R-n)*(1+R)*((R-d)**2+4*R*d*sin(phi/2)**2)))
  return Q(f,pi/2)
 a=8*(s+1)**2/pi**3*Q(conf,pi,[acos((s-1)/d)] if d>s-1 else [])
 b=2*(s+1)**2/pi**3*Q(direct,pi,[acos((1+d*d-s*s)/(2*d))] if d>s-1 else [])
 return a,b
for s,d in [(1.2,.03),(1.1,.32),(1.05,.02),(1.05,.2),(1.03,.029),(1.03,.031)]:
 a,b=calc(s,d)
 assert abs(a-b)<1e-6
 print(s,d,a,b,abs(a-b),flush=True)
