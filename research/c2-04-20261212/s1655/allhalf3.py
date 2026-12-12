from half import *
def check():
 cnt=0;fail=0
 for n in range(3,5):
  for J in I.combinations(range(len(U)),n):
   b=a[:,J]
   c=np.where(b.sum(axis=1)%2==0)[0]
   if len(c)<n or np.linalg.matrix_rank(b[c])<n:continue
   m=b@np.array(list(I.product((-1,1),repeat=n))).T
   even=np.where((abs(m).max(1)>0)&(b.sum(1)%2==0))[0]
   odd=np.where(b.sum(1)%2!=0)[0]
   m=m[:,(abs(m[odd])<=1).all(0)&(abs(m[even])<=2).all(0)]
   for mask in I.product([-1,0,1],repeat=len(even)):
    if mask.count(-1)>2:continue
    if np.any((m[even]*np.array(mask)[:,None]>=0).all(0)):continue
    # existence of cover meeting mask and all nonfixed positive in some cover
    choices=[s for s in I.combinations(range(10),3) if len(set(sum((V[y] for y in s),())))==5 and all(k==0 or ((i in s)==(k==-1)) for i,k in zip(even,mask))]
    cnt+=1
    if choices and all(0<sum(i in s for s in choices)<len(choices) for i in odd):
     fail+=1
     if fail<=6: print('fail',J,[V[i] for i in even],mask,[V[i] for i in odd],choices)
 print('total excluded,fail',cnt,fail)
if __name__=='__main__':check()
