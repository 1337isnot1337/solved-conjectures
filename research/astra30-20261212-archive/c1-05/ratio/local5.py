from splits import *
from itertools import combinations,product
import functools
from functools import cache
def data():
 print(np.round(L,4))
 # Neighbor flags i,j iff i intersect and g<.455
 for a in range(1,6):
  i=2**a-1; J=[j for j in range(1,32) if i!=j and i&j and gain(a,j.bit_count(),(i&j).bit_count())<.45457]
  v=np.array([j.bit_count() for j in J])
  print('i',a,len(J),np.bincount(v))
  for p in [.5,.5858,.75,1.]:
   b=np.array([R(a,j.bit_count(),(i&j).bit_count(),p) for j in J]);h=2*p
   # restrict consider h_i=h_j=2p
   A1=np.array([[A(j.bit_count(),k.bit_count(),(j&k).bit_count())*(2*p-1) if j&k else 1.e4 for k in J] for j in J])
   D=np.maximum(0,np.sqrt(np.outer(b,b))-A1)/np.sqrt(np.outer(h-b,h-b))
   np.fill_diagonal(D,0.)
   # weighted cap optimum clique sum L where price b/h and cross if n low
   row=D.sum(axis=1)
   print(' p',p,'b',np.round(b.max(),3),'D',round(D.max(),3),'eig',round(np.linalg.eigvalsh(D)[-1],3),'rmax',np.round([row[v==s].max(initial=0.) for s in range(1,6)],2))
if __name__=='__main__':data()
