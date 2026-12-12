from core import *
def eo(d):
 N=d.degree(); q=1+x
 h=sum(t*(2*(1-x*x))**j*q**(N-j) for j,t in enumerate(d))
 return (P(list(h)[::2])(1-x),P(list(h)[1::2])(1-x))
if __name__=='__main__':
 for m in range(2,9):
  for a in [0,1,4]:
   e,o=eo(D(m,a))
   if m<=3 and a<=1:print(m,a,e,o)
   print(m,a,[(sum(j<0 for j in u),len(u),sum(int(abs(j)) for j in u)/int(e(1))) for u in (e,o,e+o,e-o)])
