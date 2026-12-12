import warnings
from scipy.optimize import linprog, OptimizeWarning
import numpy as np
from math import comb
warnings.filterwarnings('ignore',category=OptimizeWarning)
def options(M,delta):
 coeff0=[1]
 keep={}
 for b in range(2*M):
  coeff=coeff0
  for a in range(4*M-2*b):
   total=0;tail=[]
   for z in reversed(coeff):total+=z;tail.append(total)
   for c in range(3):
    for f in range(max(0,(delta-a-2*b-c+2)//3),min(M,a-c)):
     d=a+2*b+3*f+c
     if d<delta:continue
     p=tail[a+b-1-(d-2*f)//2]/total
     imax=min((2*d-c)//3,2*b+4*f+c,M-1)
     key=(imax,c,min(f,M),min(b+2*f,2*M),min(d-c,3*M))
     if key not in keep or keep[key][0]<p:keep[key]=(p,a,b,f,d)
   coeff=[2*x+y for x,y in zip(coeff+[0],[0]+coeff)]
  coeff0=[x+2*y for x,y in zip(coeff0+[0],[0]+coeff0)]
 for c in range(3):keep[(M-1,c,M,2*M,3*M)]=(0,0,0,M,3*M+c)
 return keep

def opt(M=16,delta=0):
 keep=options(M,delta)
 data=[]
 for i in range(M):
  R=np.arange(M)
  for c in range(3):
   rows=[v for k,v in keep.items() if k[0]>=i and k[1]==c]
   p,a,b,f,d=np.array(rows).T[:,:,None]
   r=np.minimum(np.minimum(3*R,2*R+f),np.minimum(R+b+2*f,d-c))
   q=np.where(R<i,0,np.minimum(r-3*i,(3*(R-i)+2-c*2+np.minimum(c,2))//2))
   data.append((q,p.ravel(),rows))
 print('built',M,delta,len(keep),flush=True)
 # variables gammas M, cost i,c, cost i 5M
 cost=np.array([0]*4*M+[1]*M)
 A=[];B=[]
 for i in range(M):
  for coeff in [[1,1,1],[0,3,0]]:
   w=np.zeros(5*M);w[M+3*i:M+3*i+3]=coeff;w[4*M+i]=-1;A.append(w);B.append(0)
 G=np.zeros(M)
 for run in range(100):
  arg=[]
  for j,(q,p,rows) in enumerate(data):
   v=q@G+p;k=v.argmax();arg.append((v[k],*rows[k]))
   if run>0 and v[k]<r.x[M+j]+.0000001:continue
   w=np.zeros(5*M);w[:M]=q[k];w[M+j]=-1;A.append(w);B.append(-p[k])
  z=np.reshape([t[0]for t in arg],(-1,3))
  val=sum(np.maximum(z.sum(axis=1),3*z[:,1]))
  if run>0 and val-r.fun<0.00001:break
  r=linprog(cost,A,B,options={'threads':1})
  G=r.x[:M]
 print('solution',run,val,r.fun,list(np.round(G,6)))
 if not delta:
  for i in range(M):print(i,['%.3f %.3f a%d b%d f%d d%d'%t for t in arg[3*i:3*i+3]])
for d in [0,4,6,16,18,20,22]:opt(20,d)
