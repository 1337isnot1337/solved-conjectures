from core import *
from riord import check
def mat(n,a=x+1):
 v=[P([comb(2*j,j)]) for j in range(2*n+2)]
 cols=[]
 for j in range(n+1):
  cols.append(v[:n+1]);w=[]
  for i in range(len(v)-1):
   w.append(v[i+1]+a*(2*v[0] if i==0 else w[i-1]))
  v=w
 return list(map(list,zip(*cols)))
if __name__=='__main__':
 M=mat(9)
 print(check(M))
 for k in range(8):print(k,det([v[:2] for v in M[k:k+2]]))
