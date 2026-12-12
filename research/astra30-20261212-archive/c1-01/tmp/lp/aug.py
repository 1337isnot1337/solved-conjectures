from redpr import *
def aug(f,H=H,s=S,b=b,r=r,la=la,T=T,alpha=1/3,flags='',omit=(),opts=None):
 tol=1e-9
 prob=setup(f,H,s,b,r,la,T,alpha,omit,tol,strong=1)
 G,K,rec,q=prob
 R=defaultdict(Counter)
 A=len(q)-1
 for col,(v,t,mm,g) in enumerate(rec):
  for w,h in ((0,1),(1,g)):
   if 'r' in flags:R['avg',v,w][col]+=h*(sum(q[i]for i in t)-3*b)
   if 'f' in flags:R['tm',t,w][col]+=h*(q[v]-(b if w else r))
   if 's' in flags:R['alpha',t,w][col]+=h*((1 if v==A else 0)-alpha) if w else 0
   if 'm' in flags:R['marg',t][col]+=1-g if not w else 0
   if 'o' in flags:
    for i,m in zip(t,mm):
     R['colavg',i,w][col]+=h*(q[v]-(b if w else r))
   if 'd' in flags:
    for i,m in zip(t,mm):R['col',t,i,w][col]+=h*(m-(q[i] if w else r))
  if 'e'in flags and g>0:R['max',v][col]+=g*((1 if v==A else 0)-alpha)
  if 'a'in flags:
   for i in t:R['price',i][col]+=g*((1 if v==A else 0)-alpha)
  if 'z'in flags and opts is not None:
   R['Zp',v][col]+=t.count(0)-3*opts[0]; R['Zn',v][col]+=g*(t.count(0)-3*opts[0])
  if 'p'in flags and opts is not None:
   for i in t:R['pa',i][col]+=(1 if v==A else 0)-opts[1]
 if R:
  i,j,x=zip(*[(z,c,x)for z,k in enumerate(R) for c,x in R[k].items()])
  G=sp.vstack((G,coo_matrix((x,(i,j)),(len(R),G.shape[1]))),format='csr')
  K+=list(R)
 return G,K,rec,q
if __name__=='__main__':
 for h,t,al in [(H,T,.3),(H,.9*T,.3),(H,T,1/3),(H,.9*T,1/3)]:
  print('new',h,t,al)
  for flags in ['','s','o','m','d','f','sf','sm','od','mo','smofd']:
   prob=aug(grid(H),T=t,alpha=al,flags=flags)
   print(flags or 'base',int(primal(prob,False)is not None),flush=True)
