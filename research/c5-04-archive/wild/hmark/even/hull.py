import numpy as np
from scipy.spatial import ConvexHull
from functools import cache
def vertices(arr):
 vals=np.array(sorted(set(arr)))
 C=vals-vals[0]
 u,d,v=np.linalg.svd(C,full_matrices=False)
 r=(d>1e-8).sum()
 if r==0:return vals[:1]
 X=C@v[:r].T
 if r==1:return vals[[X.argmin(),X.argmax()]]
 return vals[ConvexHull(X).vertices]
@cache
def seven():
 groups={}
 for q,b,d,g,l,h in np.loadtxt("stats",int).tolist():
  v=groups.setdefault((q,b),[])
  v.extend(((d,g,l),(d,g,h)))
 return {q:[(b,*map(int,row))for (k,b),v in groups.items() if k==q for row in vertices(v)]for q in range(8)}
if __name__=="__main__":
 print([(q,len(rows)) for q,rows in seven().items()])

