from fan import *
a=np.array(U).T
def bad():
 for n in range(3,5):
  for J in I.combinations(range(len(U)),n):
   b=a[:,J]
   c=np.where(b.sum(axis=1)%2==0)[0]
   if len(c)<n or np.linalg.matrix_rank(b[c])<n:continue
   m=b@np.array(list(I.product((-1,1),repeat=n))).T
   even=np.where((abs(m).max(1)>0)&(b.sum(1)%2==0))[0]
   odd=np.where(b.sum(1)%2!=0)[0]
   for mask in I.product([-1,1],repeat=len(even)):
    if mask.count(-1)>2: continue
    if not np.any((m[even]*np.array(mask)[:,None]>=0).all(0) & (abs(m[even])<=2).all(0) & (abs(m[odd])<=1).all(0)):
     print('fail',J,mask,b.T);return
if __name__=='__main__':bad()
