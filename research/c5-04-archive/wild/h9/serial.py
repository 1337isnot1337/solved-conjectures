from sparse9 import *
import gc,resource
for n,typ in [(15,(4,2,2)),(21,(11,)),(27,(14,)),(33,(17,)),(39,(4,)+(2,)*8)]:
 val,sy,p=trial(n,n-3,typ,9,'E',3)
 print('bweights',[(i+28,round(float(t),5))for i,t in enumerate(p[9].dist@sy.primal)if t>1e-3],flush=True)
 del sy,p;gc.collect()
 print('maxrss',resource.getrusage(0).ru_maxrss,flush=True)
