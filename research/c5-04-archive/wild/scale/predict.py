from model import *
from failmeans import raw,conn
def predict(fn,verbose=False):
 js={};rt={}
 for i,line in enumerate(Path(fn).read_text().splitlines()):
  q,v,a,b=map(int,line.split())
  if q==0:
   m=v
   z=a/1e12;top=b/1e12;n=next(i for i in range(9,60,6)if i>=9 and i*(i//2)>=m)
   n=45
  else:js.setdefault(q,{})[v]=a/1e12;rt.setdefault(q,{})[v]=b/1e12
 t=n//3
 ans=0;hard=0
 for j in range(3,t//2+1):
  u=3*j;q=n-u
  count=n*comb(t,j)*raw(j)*raw(t-j)/raw(t)
  r=float(mean(n,m,u));s=float(mean(n,m,q))
  ceiling=conn(j)/raw(j)
  C=plane(js[u],js[q],r,s,ceiling)
  val=count*C
  A=plane(rt[u],js[q],r,s,ceiling)
  B=plane(js[u],rt[q],r,s,ceiling)
  ans+=val
  hard+=count*ceiling
  if verbose:print(j,'mean',round(r,1),round(s,1),'cap',round(max(js[u].values()),4),round(max(js[q].values()),4),'value',round(C,5),'adjs',round(A,4),round(B,4),'term',round(val,6))
 print('guess',m,'P',round(z,6),round(top,6),'total',round(ans,6),'raw',round(hard,6),'net',round(z-ans,6),flush=True)
if __name__=='__main__':
 for fn in sys.argv[1:]:predict(fn,True)

