from pathlib import Path
import sys,os
A=Path(os.environ["A"])
import marked_components as cm
from inspect import getsource
src=getsource(cm.estimate).replace('if n not in (35, 41, 49):','if n%3==0:').replace('for m in range((labels+2)//3, labels+1):','for m in sorted({(labels+2)//3,labels,*[i*labels//10 for i in range(4,10)]}):')
src=src.replace('charge = F(0)','charge = F(0); debug=[]').replace('charge -= bound.bottom*hit','charge -= bound.bottom*hit; debug.append((j,float(mass),float(mass*bound.upper_mean(mean)-bound.bottom*hit)))').replace('charge += sum(mass*env[q].top for q, mass in covers)','cov=sum(mass*env[q].top for q, mass in covers);charge+=cov').replace('if worst is None','print(n,m,float(full),float(charge),float(cov),float(margin),debug if m==labels else "",flush=True)\n        if worst is None')
exec(src, cm.__dict__)
for n in map(int,sys.argv[1:]):print(cm.estimate(n,A.parents[2]/'order/avoid'))

