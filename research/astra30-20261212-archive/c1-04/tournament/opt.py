import numpy as np, math
from itertools import product
P=np.linspace(-2,3.4,5401)
def minim(alpha,model):
 y=P
 p=y*y
 f=np.full_like(P,np.inf)
 for r in [alpha,1.,np.clip(p/3,alpha,1),np.clip(p/(3+math.sqrt(6)),alpha,1),np.clip(p/(3-math.sqrt(6)),alpha,1)]:
  z=np.exp(-p/(2*r))*r**(-1.5)*(y if model=='s' else 1-p/r)
  np.minimum(f,z,out=f)
 return f
for d in [1/4,.3,1/3,.35,.4,.42,.45,.5]:
 x=np.array([.25,.3,.35,.4,.425,.45,.5,.6,.7])
 for model in 'sc':
    f=minim(1-d,model)
    v=[]
    for a in (np.arange(.85,2.4001,.025) if model=='s' else np.arange(-1.8,0.5,.05)):
     for b in (np.arange(.15,1.95,.025) if model=='s' else np.arange(.5,3.5,.05)):
        c=(f-a*P+b*P**2).min()
        v.append((a,b,c,c+a*x-b*(x**2+d)))
    w=np.array([z[3]for z in v])
    k=w.max(axis=0)
    i=3
    print(f'{d:.4f}',model,' '.join('%5.3f'%z for z in k),np.round(v[w.argmax(axis=0)[i]][:3],4),flush=True)
