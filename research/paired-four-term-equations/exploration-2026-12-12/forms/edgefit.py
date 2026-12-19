from cs import *
p=np.array([.1245103,.1662367,.0763256,.2979948,1.2668773,.2823778])
def cost(x,verbose=False):
 a,b,g,c,d,k=x
 cost=1/a
 for w,n in [(.25,2),(.75,2),(1.,1)]:cost=cost+n*S/((a-b*w-g*w*w)*S+2*w/6)
 cost*=8/(6**3)
 h=c+d*S/(1+k*S)
 lam=2/(6*(S+1e-30))-b
 disc=np.sqrt(lam**2+4*a*g)
 u=(disc+lam)/(2*a)
 v=-g/a/u
 def f(t):
  y=np.sqrt(1+t)
  return ((y-1)/(y+1))**6/y
 red=4*S*.8*8/36*((f(u)*u-f(v)*v)/disc)
 if verbose:
  for i in [0,1,2,4,8,12,15,25,35,45,60,80,100,120,140,155,160]:
   print(round(S[i],4), round(cost[i]/h[i]-1,6), round(red[i]/h[i],6),flush=True)
 return (cost-red)/h-1
def obj(x):
 a,b,g,c,d,k=x
 if min(x)<0 or b+g>2/m or b+g-a>1/m or a>=2-2*cos(pi/8):return 10+sum(x)
 ratios0=ratios(x)
 ratios0[0]=max(cost(x))
 return max(max(ratios0),np.max(-seam(x)*4) if max(ratios0[1:])<0 else max(ratios0[1:])+.01)
if __name__=='__main__':
 cost(p,True)
 for j in range(4):
  delta=.02 if j==0 else .01
  options={'maxiter':170,'xatol':2e-6,'initial_simplex':np.vstack([p,p*(np.ones((6,6))+np.eye(6)*delta)])}
  z=minimize(obj,p,method='Nelder-Mead',options=options)
  p=z.x
  print('fit',j,round(z.fun,7),np.round(p,7),np.round(ratios(p),6),np.round(seam(p),7),flush=True)
