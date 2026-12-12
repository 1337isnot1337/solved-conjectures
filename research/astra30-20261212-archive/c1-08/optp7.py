r=7; a=r/(2*(r-1))
def optimize(x,t):
 p=1-x
 def bound(u):
   z=min(t,a*u)
   d=((1-2*z/r)**r-1+2*z)/z**2 if z else 1/a
   k=max(a,1/d,t)*u
   for _ in range(12): k=max(k,1-t+t*u-(1-(t+k)/r)**r)
   if u<=1: D=max((k-t*u)/2,k*(1-u)-t*p+a*u*u)
   else:
    ku=max(k,(a*u*u-t*p+t*u/2)/(u-.5))
    D=(ku-t*u)/2
   return D+max(2*p-u,0)*t+t*(1-2*x)
 return min(bound(p),bound(2*p),bound(1))
def limit(t):
 l,r=0,.33
 for _ in range(32):
  x=(l+r)/2
  if (5-optimize(x,t))**6/6**6>x:l=x
  else:r=x
 return r
if __name__=='__main__':
 tps=[(t/1000,limit(t/1000)) for t in range(1,1001)]
 for t,x in tps[9::50]:print(t,round(x,6))
 for gamma in [400,500,600,700,800,900,1000,1100]:
  A,t,x=min((1/t+gamma*(.184-x)/(1-x),t,x) for t,x in tps)
  print(gamma,A,t,x,5*A-.104*gamma-38.84)
