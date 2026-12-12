from models import *
from median import prob
def info(T,P=None,show=True):
 if P is None:P=list(range(len(T)))
 tot=[]
 gs=[sum(1<<x for x in P[j:j+3])for j in range(0,len(T),3)]
 for i,v in enumerate(P):
  r=[(g&T[v]).bit_count() for g in gs]
  c=r[i//3];r[i//3]=-1
  a,b,f=[r.count(j)for j in [1,2,3]]
  p=prob(a,b,c+f)
  if show:print(f"{v:2} d{T[v].bit_count():2} c{c} p{p:.3f} {''.join(str(s) if s!=-1 else '.' for s in r)} {''.join(str((T[v]>>w)&1)for w in P)}")
  tot.append(p)
 return sum(tot)
def sample(n,i):
 return [int(x.strip()[::-1],2)for x in open('sample%d-%d'%(n,i))]
if __name__=='__main__':
 T=sample(27,2)
 print(info(T))
