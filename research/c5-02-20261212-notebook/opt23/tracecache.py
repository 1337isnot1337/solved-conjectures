import lpl
from lpl import *
import mgram
q=[];l=[]
for k in range(2,9):
 v=np.ones(len(G),np.int8)
 for j in range(k):v*=E(j,(j+1)%k)
 q.append(lin(v))
 if k<8:
  v=np.ones(len(ug),np.int8)
  for j in range(k):v*=E(j,(j+1)%k,ug)
  l.append(ma(np.zeros(len(ug),np.int32),v=v).toarray()[0])
np.savez('tracecache.npz',q=q,l=l)
