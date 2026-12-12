from hmopt import *
from svopt import single,change
def cond(M,a=.57):
 # for each fixed T, independently maximize K2 over possible H design on D. Disjoint weights only
 C=M.C
 A=C.view(3,0);J=C.view(3,3);m=M.K.sum(axis=(1,2))
 s,t=defaultdict(list),defaultdict(list)
 for k in C.entries(3,3):s[C.canon(C.blades(k)[0])].append(k)
 data={}
 for k,v in zip(J,m[M.d1:]):data[k]=v
 Z={}
 for i,p in enumerate(A):
  x,_=C.blades(p);idx=s[p]
  M0=[];M1=[];M2=[];names={};y0=[];c=[]
  for j,k in enumerate(idx):
   x,y=C.blades(k)
   y0.append(float(y==x or C.forced(y)))
   for b in C.delete(k):
    M0.append(names.setdefault(b,len(names)));M1.append(j);M2.append(float(C.depth(k))/C.depth(b))
   c.append(data.get(k,0)*C.depth(k)/C.depth(p))
  mat=sp.csr_matrix((M2,(M0,M1)),shape=(len(names),len(idx)))
  b=np.array(y0)
  r=linprog(-1e7*np.array(c),A_eq=mat,b_eq=np.full(mat.shape[0],3.),bounds=np.stack((b,np.ones(len(b))),axis=1),method="highs-ds",options={'threads':1})
  if not r.success:raise ValueError(r.message)
  Q=np.array(c)@r.x
  Z[change((4,)+(2,)*8,x)[0]]=(m[i+1],Q,0,0)
 return single((4,)+(2,)*8,m[0],Z,a)
if __name__=='__main__':
 cond(Model(Cases(8,4)))

