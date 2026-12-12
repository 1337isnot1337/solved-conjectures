from bern2 import compute, pol
from tall import removals, fillings, pair_bound, add_product
X=compute(22)
n=0
for shape,C in X.items():
 A=[-a for a in fillings(shape,1,1,False)]
 for k,u in removals(shape):
  if k!=1:continue
  for j,v in removals(u):
   if j==1:add_product(A,(1,6,9),fillings(v,1,0,True))
 B=[0]*23
 for q,x in C.items():
  for i,t in enumerate(pol(q,22)):
   B[i]+=t*x
 if A!=B:raise RuntimeError((shape,A,B))
 n+=1
print(n,'identical polynomials',pair_bound(3),pair_bound(4))
