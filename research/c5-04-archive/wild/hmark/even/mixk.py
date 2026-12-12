from ekernel import *
from ekernel import uncond as uncond_even
import mKernel as mk
@cache
def root(tps):
 rows=[]
 labels={}
 for p in tps:
  a=[]
  for j,m in enumerate(p):
   k=labels.setdefault((m,)+tuple(sorted(p[:j]+p[j+1:])),len(labels))
   a.append((k,m*2/N))
  rows.append(a)
 mat=np.zeros((len(rows),len(labels)))
 for i,row in enumerate(rows):
  for j,e in row:mat[i,j]+=e
 return tuple(labels),mat

@cache
def uncond(tps,k):
 if k[0] in ('one','rho') or k[1]%3:return uncond_even(tps,k)
 if k[0]=='mean':
  _,h,i=k;t=(N-1-h)//3
  y=sum(float(w)*(N-1)*comb(t,j)*comb(N//2-1,(i[0]+3*j)//2)/comb(N-1,i[0]+3*j) for j,w in terms(t,i))
  return np.full(len(tps),y)
 _,h,i,j,l=k;assert k[0]=='raw'
 t=(N-1-h)//3
 rt,mix=root(tps)
 M=mk.atom(N-1,h,rt,i[0],j[0],l)
 return mix@sum(float(a*b)*M[:,u,v] for u,a in terms(t,i) for v,b in terms(t,j))

