from collections import Counter
for h in range(4,15,2):
 n=h-1
 L={tuple([0]*n)}
 for F in [range(i,i+2) for i in range(n-1)]+[range(n),range(n-1),range(1,n)]:
  K=set()
  for m in L:
   for j in F:
    if m[j]<2:
     v=m[:j]+(m[j]+1,)+m[j+1:]
     K.symmetric_difference_update([v])
  L=K
 print(h,len(L),min(L,default=None),max(L,default=None),flush=True)
