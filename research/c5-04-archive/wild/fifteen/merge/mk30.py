from color5 import *
from dprep import q,potentials
y=np.rint(np.load("pch4.npz")["y"]*100000000).astype(np.int64)
p=potentials(y[:len(q.b)])
with open('start30.txt','w')as f:
 for (d,x),row in sorted(p.items(),key=lambda it:(sum(it[0][1][5:]),it[0])):
  assert not x[4]+x[8]+x[9]
  print(d,*x[:4],*x[5:8],*row,file=f)
o=len(q.b)
def name(n):
 t=n%10
 return ("B" if t>=5 else "A")+str(t%5)+["","+","z"][n//10]
with open("pairs30.txt","w")as f:
 for k in (5,4,3,2):
  Z=projections(k)
  i,j=np.triu_indices(30)
  keep=np.flatnonzero(Z[:,i,j].sum(axis=0))
  R=data(k,q)
  print(k,len(keep),R.shape)
  assert len(keep)==R.shape[0]
  for a in keep:
   print(k,name(i[a]),name(j[a]),int(y[o]),file=f)
   o+=1
assert o==len(y)
