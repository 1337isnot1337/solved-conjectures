from l import *
import scipy.linalg as la
from tab import shapes,tabs
def grams(src='gram.txt'):
 inp=open(src)
 for sh in shapes(12,12,4):
  t=tabs(sh)
  if not t:continue
  s=inp.readline()
  if not s:return
  n=int(s);assert n==len(t)
  rows=[];cols=[];vals=[]
  for i in range(n):
   for j in range(i+1):
    s=inp.readline()
    if not s:return
    w=list(map(int,s.split()))
    for k,c in zip(w[::2],w[1::2]):
     rows.append(i*n+j);cols.append(k);vals.append(c)
     if i!=j:rows.append(j*n+i);cols.append(k);vals.append(c)
  yield sh,n,sp.coo_matrix((np.array(vals,dtype=float),(rows,cols)),shape=(n*n,N)).tocsc()
def solution(m,b):
 return np.array([math.comb(m,a)*math.comb(b,y)/math.comb(220,a)/math.comb(220-a,y) for a,y in zip(A,B)])
def thin(m=70,b=96,output=False):
 sol=solution(m,b)
 for sh,n,G in grams():
  H=(G@sol).reshape(n,n);x=1/np.sqrt(np.maximum(np.diag(H),1e-14*max(1,H.max())))
  val,vec=la.eigh(x[:,None]*H*x)
  pos=val>1e-7
  if val.min()<-1e-6:print('negative',sh,val.min(),flush=True)
  if output:print(sh,n, pos.sum(),val.min(),val[pos].min(initial=100),G.nnz,flush=True)
  if not pos.any():continue
  T=x[:,None]*vec[:,pos]/np.sqrt(val[pos]);p=T.shape[1]
  J=sp.csr_matrix(np.kron(T.T,T.T))@G
  J.data[np.abs(J.data)<1e-7]=0;J.eliminate_zeros()
  yield sh,n,p,J
if __name__=='__main__':
 gramslist=list(thin(output=True));print(sum(p*p for _,n,p,G in gramslist))
