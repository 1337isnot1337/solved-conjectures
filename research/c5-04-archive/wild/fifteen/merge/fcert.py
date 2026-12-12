from fsmall import *
q=Setup()
for m,jmax in [(4,7),(4,4),(3,7)]:
 z=q.optimize(lambda h,j,d,e:(not d+e and h<=m and j<=jmax))
 if z.status:break
 if z.fun<1e-8:continue
 y=z.eqlin.marginals
 np.save(f'dual{m}{jmax}.npy',y)
 row=np.zeros(len(q.col),dtype=np.int64)
 for x in q.nodes[6]:
  h,j,d,e=tag(x)
  row[q.col[6,x]]=int(not d+e and h<=m and j<=jmax)
 for scale in (10000,1000000,100000000):
  v=np.rint(y*scale).astype(np.int64)
  r=(scale*row-q.A.astype(np.int64).T@v)
  low={}
  for key,i in q.col.items():
   tag0=(key[0],len(key))
   low[tag0]=min(low.get(tag0,0),int(r[i]))
  s=int(q.b@v)+sum(low.values())
  print('lower',s,scale,5005*s/scale,'nnz',np.count_nonzero(v),'range',np.max(abs(v)), 'sum',sum(low.values()),flush=True)

