from testprice import *
import gzip,json,time
from pathlib import Path
def pairs(p,w):
 names={}
 ids=[]
 for mask in w:
  row=[]
  x=mask
  while x:
   z=x&-x;x-=z
   m,h=change(p,mask^z)
   row.append(names.setdefault(m,h)and m)
  ids.append(row)
 return names,ids
def gen(root,f):
 save={}
 if Path(f).exists():save=json.loads(Path(f).read_text())
 den=10**14
 for i,(p,z,w)in enumerate(priced(root)):
  label=','.join(map(str,p))
  if label in save:continue
  start=time.process_time()
  data=inputs(p,z,w)
  v,lam,x=test(data,.0065,.01415,.0056)
  _,_,G,m,text,S=data
  names,ids=pairs(p,w)
  t={k:round(u*den/s)for (k,s),u in zip(names.items(),lam)}
  obj=(S-setup(-.0009,.01415)[:,None]/741)*den
  ps=np.array([sum(t[k]for k in row)for row in ids])
  costs=np.vstack([np.zeros(len(w)),obj])-np.arange(4)[:,None]*ps
  costs[np.arange(4)[:,None]<m[None,:]]=-1e25
  wt=1482*z+(3*sum(s*t[k]for k,s in names.items())+text@np.max(costs,axis=0))/den-.0065*(p[0]==2)
  assert abs(wt-v)<3e-8,(p,wt,v,m)
  print(i+1,label,len(w),len(t),round(wt,10),round(time.process_time()-start,3),flush=True)
  save[label]=[round(wt,12),[t[k]for k in sorted(t)]]
  if i%5==4 or i==384:Path(f).write_text(json.dumps(save,separators=(',',':')))
 Path(f).write_text(json.dumps(save,separators=(',',':')))
if __name__=='__main__':gen(*sys.argv[1:])

