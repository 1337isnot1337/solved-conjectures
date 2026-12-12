import sympy as s
from itertools import combinations
a,b,c,d=s.symbols("a b c d");u,v,w,z=s.symbols("u v w z")
x=(a,b,c,d);y=(u,v,w,z)
f=lambda r,y:r*(y-r)
def solve(t,h):
 eq=[f(x[i],y[t[i]])-f(x[h[i]],y[h[i]]) for i in range(4)]
 ans=s.solve(eq,y, dict=True)
 print(t,h,'ans',len(ans))
 if not ans:return
 out=[s.factor(ans[0].get(y[i],y[i])) for i in range(4)]
 print(out)
 for name,q in [('w',[s.factor(out[i]-x[i]) for i in range(4)]),('wn',[s.factor(out[t[i]]-x[i]) for i in range(4)]),('y',out),('z',[s.factor(f(x[i],out[i])) for i in range(4)])]:
  print(name,q if name!='y' else '')
  print([s.factor(q[i]-q[j]) for i,j in combinations(range(4),2)])
solve((1,2,3,0),(3,0,1,2))
