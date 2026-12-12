from pathlib import Path
import sys,os
A=Path(os.environ["A"])
import marked_components as cm
from inspect import getsource
import functools
origin=getsource(cm.component_counts)
def modify(e):
 exec(origin.replace('if n == 35 else','if n == 35 else').replace('((1,) if size == 1 else ())',f'({tuple(range(1,e+1))} if size == 1 else ())'),cm.__dict__)
src=getsource(cm.estimate).replace('if n not in (35, 41, 49):','if n%3==0:').replace('for m in range((labels+2)//3, labels+1):','for m in sorted({(labels+2)//3,labels,*[i*labels//10 for i in range(4,10)]}):')
src=src.replace('charge = F(0)','charge = F(0); debug=[]').replace('charge -= bound.bottom*hit','charge -= bound.bottom*hit; debug.append((j,float(mass),float(mass*bound.upper_mean(mean)-bound.bottom*hit)))').replace('charge += sum(mass*env[q].top for q, mass in covers)','cov=sum(mass*env[q].top for q, mass in covers)').replace('if worst is None','print(n,m,float(full),float(charge),float(cov),float(2*full-charge), debug if m==labels else "",flush=True)\n        if worst is None')
exec(src, cm.__dict__)
for k in (3,4,5):
 print('K',k);modify(k);print(cm.estimate(43,A.parents[2]/'order/avoid'))

