from variants import *
from small import build
import json,sys
if __name__=='__main__':
 if not os.path.exists('lookup.npy'):D=lookup();np.save('lookup',D)
 else:D=np.load('lookup.npy')
 Z=np.fromfile('O5.dat',dtype='uint8').reshape(-1,10)
 S,f=build();W=np.load('W6.npy')*32+np.load('W12.npy')
 start=time()
 Gs={}
 for m,G in json.load(open('samples.json')).items():
  if W[int(m)]:continue
  T=hist(G,D);W+=T;Gs[m]=G
  print('seed',m,int(sum(W>0)),int(sum(T>0)),flush=True)
 np.save('rich',W)
 order=np.argsort(np.load('c5g.npy'))
 zz=[];t=0
 for m in order:
  if W[m]:continue
  z=Z[m];t+=1
  S.conf_budget(70000)
  b=S.solve_limited(assumptions=[f(i,j,int(z[j*(j-1)//2+i]))for j in range(5)for i in range(j)])
  if b:
   L=set(S.get_model());G=[[next(c for c in range(6) if f(i,j,c)in L)for j in range(12)]for i in range(12)]
   X=hist(G,D);assert X[m]>0;W+=X;Gs[str(m)]=G
   np.save('rich',W)
   json.dump(Gs,open('rich.json','w'))
  elif b is None:zz.append(int(m))
  if b or t%200==0:print('n',t,'case',m,'found',b,'support',int(sum(W>0)),len(Gs),len(zz),round(time()-start,1),flush=True)
 print('done',t,len(Gs),len(zz),zz[:50],sum(W>0))
 S.delete()
