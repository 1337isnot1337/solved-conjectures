from model import *
import marked_components as cm
from inspect import getsource
original=getsource(cm.component_counts)
@cache
def metrics(n,e):
 exec(original.replace('((1,) if size == 1 else ())',f'({tuple(range(1,e+1))} if size == 1 else ())'),cm.__dict__)
 b=next(iter(cm.profiles(n,0).values()))
 rows=cm.profiles(n,2);first=cm.profiles(n,1)
 t=n//3
 p1=F(t,comb(n,3));p2=p1*F(t-1,comb(n-3,3))
 loads=[(j,n*mass,p2*cm.two_inside(n,j,rows)) for (j, _),mass in b.items() if mass]
 return first,loads,p1,p2
def lower(n,m,e,a=None,b=None,verbose=False):
 if not a:a=m
 if not b:b=m
 root=prep(n,a,b)
 w=comb(n,2);t=n//3;u=3*t
 def tab(q):return [tuple(map(int,s.split()[1:]))for s in (root/f'root-{q}.txt').read_text().splitlines()]
 def env(q):
  return cm.table_envelope(tab(q),*cm.distinct_interval(n,1,n,w,m,q))
 full=F(tab(n)[m][0],10**8)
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
   z=order*pair
   y=z//ins
   hit=max(hit,((2*y+2)*ins-z)/((y+1)*(y+2)))
  C-=bound.bottom*hit
  D+=C
  if verbose:print('j',j,'raw',float(mass),'hit',float(ins/mass),float(hit/mass),'p',float(bound.bottom),float(bound.upper_mean(mean)),'cost',float(C))
 costs,allx=covered_masses(n)
 exc=F(0)
 for q,h in costs:
  if q<3*(e+1):continue
  exc+=h*prod(min(F(1),F(3,3*i-2))for i in range(2,t-q//3))*env(q).top
 print('mark',n,m,e,'P',round(float(full),6),'D',round(float(D),6),'budget',round(float(2*full-D),6),'S',round(float(exc),6),'net',round(float(2*full-D-exc),6),flush=True)
 return 2*full-D
if __name__=='__main__':
 n=int(sys.argv[1])
 for mi in sys.argv[2:]:
  m=int(mi)
  for e in (2,3,4):
   lower(n,m,e,verbose=m==comb(n,2)and e==3)

