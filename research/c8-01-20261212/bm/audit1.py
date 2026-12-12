from math import comb
import mpmath as mp
mp.mp.dps=48
maximum=mp.mpf(0)
def B(n,x):return sum(comb(n+j,j)*comb(2*n-2*j,n-j)*x**j for j in range(n+1))
for r in map(mp.mpf,['0.001','0.3','0.6','0.91','0.995']):
 d=(1-r)/2;p=1-d*d;q=d*d;R=16/(3-r)
 for n in (0,1,2,11,28):
  def a(t):
   u=p*t**4
   if not u:return mp.mpf(0)
   return u**n*4*p*t**3*mp.sqrt(1-d)/(mp.pi*mp.sqrt(2*p*u*(1-u))*mp.sqrt(d+mp.sqrt(p*(1-u)/u)))
  def b(t):
   u=p+q*mp.sin(t)**2
   return u**n*2*mp.sqrt(1-d)*mp.sqrt(d+d*mp.sin(t)/mp.sqrt(u))/(mp.pi*mp.sqrt(p))
  f=(mp.quad(a,[0,mp.mpf('.9'),1])+mp.quad(b,[0,mp.pi/2]))*R**n
  v=abs(f/B(n,1+r)-1);maximum=max(v,maximum)
  assert v<mp.mpf('1e-37'),(r,n,v)
 print('lower', r,mp.nstr(maximum,4),flush=True)
for x in [mp.mpc('2.01','.1'),mp.mpc('3.1','1.7'),mp.mpc('19','20'),mp.mpc('4','0')]:
 for n in (0,1,2,11,28):
  def g(t):
   u=mp.sin(t)**2
   return u**n*mp.sqrt(x)*sum(1/mp.sqrt(x-2+2*j*mp.j*mp.cot(t)) for j in (1,-1))/mp.pi
  breakpt=mp.acot(x.imag/2) if x.imag else mp.pi/2
  f=mp.quad(g,[0,breakpt,mp.pi/2])*(4*x)**n
  v=abs(f/B(n,x)-1);maximum=max(v,maximum)
  assert v<mp.mpf('1e-37'),(x,n,v)
 print('upper',x,mp.nstr(maximum,4),flush=True)
