import numpy as np
import scipy.optimize as opt
from scipy.sparse import csr_matrix
for allodd in [0,1]:
 for M in [2,4,8,16]:
  L=40*M
  x=np.arange(M,L+1); n=len(x); rows=[]; cols=[]
  def row(coeff):
    i=rows[-1]+1 if rows else 0
    for t in coeff:rows.append(i);cols.append(t-M)
  for a in x:
   for b in x:
    if a+2*b>L:break
    row([a,b,b,a+2*b])
   if allodd:
    for k in range(5,L//a+1,2):row([a]*k+[a*k])
  A=csr_matrix((np.ones(len(rows)),(rows,cols)),shape=(rows[-1]+1,n))
  ans=opt.linprog(M/x**2,-A,-np.ones(A.shape[0]),bounds=(0,1),method='highs')
  print(allodd,M,1-ans.fun,[(round(int(a)/M,2),round(float(v),5)) for a,v in zip(x,ans.x) if a==M or abs(v-ans.x[a-M-1])>0.001][:24],flush=True)
