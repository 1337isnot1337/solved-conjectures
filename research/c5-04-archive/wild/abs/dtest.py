from plp import *
def chart(values,v0,v1,goal):
 xy=points({i:r[1]/1e8 for i,r in enumerate(values)if v0<=i<=v1 and r[1]>=r[0]})
 ans=max((p for i,p in xy if i>=goal-1e-6),default=0.)
 for (a,b),(c,d) in zip(xy,xy[1:]):
  if a<=goal<=c:return max(ans,(b*(c-goal)+d*(goal-a))/(c-a))
 if ans==0:raise ValueError(goal,v0,v1)
 return ans
def lower(n,m,e,rate,tab,verbose=False):
 w=comb(n,2);t=n//3;u=3*t
 def env(q):
  return cm.table_envelope(tab[q],min(i for i,row in enumerate(tab[q])if row[0]<=row[1]),len(tab[q])-1)
 full=F(tab[0][m][0],10**8)
 first,loads,p1,p2=metrics(n,e)
 order=min(m*(m-1),m*(m+8)-F(9*m*m,n))
 D=F(0)
 for j,mass,pair in loads:
  q=u-3*j
  if not q:raise ArithmeticError()
  ins=out=F(0)
  for (_,r,i),row in first.items():
   cnt=w if i and r else 3*m-w if i or r else (n-6)*m+w
   ins+=cnt*row.get((j,1),0)*p1
   out+=cnt*row.get((j,0),0)*p1
  bound=env(q)
  mean=out*comb(q-1,2)/mass
  C=mass*bound.upper_mean(mean)
  hit=ins/j
  if ins:
   z=min(float(order*pair),MM(n,m,e)[j])
   y=z//ins
   hit=max(hit,((2*y+2)*ins-z)/((y+1)*(y+2)))
  values=tab[q]
  v0,v1=bound.vmin,bound.vmax
  goal=max(float((mass*mean-hit*v1)/(mass-hit)),v0)
  C=float(mass-hit)*chart(values,v0,v1,goal)
  if j==2:C*=F(100-rate,100)
  D+=C
  if verbose:print('j',j,'raw',float(mass),'hit',float(ins/mass),float(hit/mass),'p',float(bound.bottom),float(bound.upper_mean(mean)),'cost',float(C))

 return float(full),float(D)


if __name__=='__main__':
 n=43
 for m in (903,780,630,450):
  for rate in (0,25,35):
   tab=data(n,m,rate)
   for E in (2,3,4,5):
    P,D=lower(n,m,E,rate,tab,verbose=E==3 and not rate and m==903)
    B,S,Y,A=bcost(n,m,E,rate,tab)
    print(n,m,rate,E,'P',round(P,5),'D',round(D,5),'budget',round(2*P-D,5),'B',round(B,5),[round(float(i),5)for i in (S,Y,A)],'net',round(2*P-D-B,6),flush=True)

