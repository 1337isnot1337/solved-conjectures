from cyclecover import *
def oddpaths(L,p,trip):
 f,g,sign=cals(L)
 u,w,v=trip
 x,y=steps(trip)[:2]
 par=int((sign[x]>0)^(sign[y]>0))^1
 adj=p[:,u]+2*p[:,w]+p[:,v]
 rows=[]
 for a,b in I.product(range(2),repeat=2):
  # x incoming states 0 and 1 on u, target x^par on v
  rows.append(np.array([d[E[u][1],E[w][a]]+d[E[w][1-a],E[v][par]]+d[E[u][0],E[w][b]]+d[E[w][1-b],E[v][1-par]] for d in map(lambda z:D(z)[0],L)])-adj)
 return np.array(rows)
def sk(L,c):
 r=lpsetC(L,c)
 p=r.x[:9*len(L)].reshape((len(L),9))
 t=inspect(L,r)[0]
 for a in t:
  v=[]
  for i in range(len(a)):
   q=a[i-1],a[i],a[(i+1)%len(a)]
   rows=oddpaths(L,p,q)
   if any(np.max(b)<1.e-7 for b in rows):v.append(i)
  print(a,v,flush=True)
if __name__=='__main__':
 for k,L in enumerate(reduce_fan()):
  if k in (25,26,28,37,38):
   print('K',k);sk(L,list(cycles(L)))
