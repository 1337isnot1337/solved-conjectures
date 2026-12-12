from offdiagonal import *
import json
import sys,time
from pathlib import Path
from testprice import inputs, test
from outerdef import priced
from pricelist import pairs

def solve_group(file, dest):
 raw=json.loads(Path(dest).read_text()) if Path(dest).exists() else {}
 with open(file)as stream:
  for i,(p,z,w) in enumerate(priced(file)):
   label=','.join(map(str,p))
   if label in raw:
    next(stream);n=int(next(stream))
    for j in range(n):next(stream)
    continue
   start=time.process_time()
   data=inputs(p,z,w)
   v,lam,x=test(data,.0065,.01415,.0056)
   names,ids=pairs(p,w)
   t={k:round(u*SCALE/s)for (k,s),u in zip(names.items(),lam)}
   nextline=next(stream).split()
   r, *q, zz=map(int,nextline)
   assert r==len(p) and tuple(q)==p
   n=int(next(stream));rows=[tuple(map(int,next(stream).split())) for _ in range(n)]
   price=[t[k] for k in sorted(t)]
   bound=upper(p,zz,rows,price)
   assert abs(float(bound)-v)<1e-8,(p,bound,v)
   print(i+1,label,len(w),len(t),round(float(bound),11),round(time.process_time()-start,3),flush=True)
   raw[label]=price
   if i%5==4 or i>=375:Path(dest).write_text(json.dumps(raw,separators=(',',':')))
 Path(dest).write_text(json.dumps(raw,separators=(',',':')))
if __name__=='__main__':solve_group(sys.argv[1],sys.argv[2])

