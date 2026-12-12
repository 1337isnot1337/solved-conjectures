from hcert import *
from collections import Counter
from pathlib import Path
import signal
import highspy

def fast_ray(X, tim=5.0):
 keep=np.flatnonzero(np.any(np.abs(X)>1.e-10,axis=1))
 A=csr_matrix(X[keep,:])
 m,n=A.shape
 h=highspy.Highs()
 for key,val in (('output_flag', False),('threads',1),('simplex_iteration_limit',1200),('time_limit',tim),
            ('dual_feasibility_tolerance',1.e-8),('primal_feasibility_tolerance',1.e-8)):
  h.setOptionValue(key,val)
 # solve min cost such that A^T y >= 1
 inf=highspy.kHighsInf
 h.addRows(n,np.ones(n),np.full(n,inf),0,np.zeros(n+1,dtype=np.int32),np.zeros(0,dtype=np.int32),np.zeros(0))
 h.addCols(m,np.ones(m),np.zeros(m),np.full(m,inf),A.nnz,A.indptr,A.indices,A.data)
 h.run()
 y=np.zeros(len(X))
 y[keep]=h.getSolution().col_value
 if y.sum()<=0:return None
 y/=y.sum()
 if (y@X).min()<1e-10 or y.min() < -1e-8:return None
 return y


def root(hup=72000000):
 return (bstart[0],bstart[1][:3]+(hup,))
def solutions(path='trial.tree',hup=72000000,stop=0,maxdepth=30):
 seed=root(hup)
 start=tm();walk=Counter();prev=Path(path)
 wtime=time.time();last=wtime
 past=prev.read_text().splitlines() if prev.exists() else []
 handle=prev.open('a',buffering=1)
 counts=Counter()
 def store(row):
  handle.write(json.dumps(row,separators=(',',':'))+'\n')
 def visit(B,depth=0):
  nonlocal last
  con=contract(B)
  if con is None:
   counts['drop']+=1;return
  b,pp=con;box=make(pp)
  k=counts['entered'];counts['entered']+=1
  if k<len(past):
   j=json.loads(past[k])
   if type(j) is list:
    counts['resume']+=1;return
  else:
   h=dims(b);h[3]/=7;j=int(np.argmax(h));width=h[j]
   tag=int(np.log2(width)*2)/2
   if time.time()>last+90:
    last=time.time()
    print('stats',depth,k,width,dict(counts),round(tm()-start,3),round(last-wtime,3),flush=True)
   if stop and k>=stop:raise KeyboardInterrupt
   if k!=50 and width<.36:
    for ty in (1,0):
     if ty==0 and width>.20:break
     X=mat(box,ty=ty,flags='bsegza')
     X[86 if ty else 181]=0; y=fast_ray(X)
     counts['lp'+str(ty)]+=1
     if y is not None:
      bq=quantize(y,X)
      store([ty,*[val for j0,z in enumerate(bq) if z>0 for val in (j0,int(z))]])
      walk[ty,tag]+=1;counts['pass'+str(ty)]+=1
      return
   if depth>=maxdepth or width<.00035:
    print('uncovered',depth,np.array(b)/N,pp,flush=True)
    store([-1]);counts['fail']+=1
    if counts['fail']>=5:raise KeyboardInterrupt
    return
   store(j)
  for sub in split(b,j):visit(sub,depth+1)
 try:visit(seed)
 except KeyboardInterrupt:print('stopped')
 print('done',dict(counts),dict(walk),round(tm()-start,3),round(time.time()-wtime,3),flush=True)
 handle.close()
if __name__=='__main__':
 solutions(*sys.argv[1:])
