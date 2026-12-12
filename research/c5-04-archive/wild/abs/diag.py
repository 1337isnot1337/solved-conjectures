from pathlib import Path
import sys,os
A=Path(os.environ["A"])
import marked_components as cm
from inspect import getsource
n=int(sys.argv[1])
src=getsource(cm.estimate).replace('if n not in (35, 41, 49):','if n%3==0:').replace('for m in range((labels+2)//3, labels+1):','for m in [int(labels*.7),labels]:')
src=src.replace('charge = F(0)','charge = F(0); debug=[]').replace('charge -= bound.bottom*hit','charge -= bound.bottom*hit; print(j,*[round(float(u),5) for u in [mass,inside/mass,ordered*pair_bound/mass,hit/mass,bound.bottom,bound.upper_mean(mean),bound.top,mean, mass*bound.upper_mean(mean)-bound.bottom*hit]])').replace('charge += sum(mass*env[q].top for q, mass in covers)','cov=sum(mass*env[q].top for q, mass in covers);charge+=cov').replace('if worst is None','print(n,m,float(full),float(charge),float(cov),float(margin),flush=True)\n        if worst is None')
exec(src, cm.__dict__)
print(cm.estimate(n,A.parents[2]/'order/avoid'))

