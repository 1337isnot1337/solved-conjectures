from itertools import combinations
from math import comb
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow
def words(n,r,x=0):
 return [sum(1<<j for j in S)+x for S in combinations(range(int(bool(x)),n),r-int(bool(x)))]
def check(k):
 n=2*k
 m=(1<<n)-1
 lower=words(n,k-1)
 middle=words(n,k,1)
 h=lambda x,i: (x&((1<<i)-1)).bit_count()*2-i
 def plus(x): return x|1<<next(i for i in range(n) if h(x,i+1)<0)
 def after(y):return y&(y-1)
 def heights(columns):return np.array([[h(x,i) for i in range(1,n)] for x in columns],dtype=np.int16)
 hs=heights(middle)
 def allowed(u,v):
  i,j=heights([u,v])
  return np.where(((hs>=i).all(axis=1)|(hs>=j).all(axis=1))&((-hs>=i).all(axis=1)|(-hs>=j).all(axis=1)))[0]
 targets=[allowed(plus(x),after(m^x))for x in lower]
 N=2+len(lower)+len(middle)
 A=len(lower)+1
 rows=[0]*len(lower)+list(range(A,N-1))
 cols=list(range(1,A))+[N-1]*len(middle)
 data=[k+1]*len(lower)+[2*k]*len(middle)
 for i,T in enumerate(targets,1):
  rows.extend([i]*len(T));cols.extend(A+T);data.extend([100000]*len(T))
 C=csr_matrix((data,(rows,cols)),shape=(N,N))
 result=maximum_flow(C,0,N-1)
 print(k,len(lower),len(middle),result.flow_value,(k+1)*len(lower),len(data),flush=True)
 if result.flow_value<(k+1)*len(lower):
  from scipy.sparse.csgraph import breadth_first_order
  L=breadth_first_order(C-result.flow,0,return_predecessors=False)
  fmt=lambda x: bin(x)[2:].zfill(n)[::-1]
  print('deficiency',len(L),[fmt(lower[x-1])for x in L if 1<=x<A][:10], [fmt(middle[x-A]) for x in L if x>=A][:10],flush=True)
for k in range(2,8): check(k)
