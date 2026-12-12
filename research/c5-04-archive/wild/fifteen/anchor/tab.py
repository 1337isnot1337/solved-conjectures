from itertools import product
def shapes(n,lim,r):
 if n==0:yield () ;return
 if r==0:return
 for i in range(min(n,lim),0,-1):
  for s in shapes(n-i,i,r-1):
   yield (i,)+s
def ssyt(sh, cnt):
 # remove largest
 if len(sh)>len(cnt):return
 if not cnt:
  if not sh: yield ()
  return
 for p in product(*(range((sh+(0,))[i+1],k+1)for i,k in enumerate(sh))):
  if sum(p)==sum(cnt[:-1]):
   for w in ssyt(tuple(x for x in p if x),cnt[:-1]):
    yield w+(tuple(k-i for k,i in zip(sh,p)),)
C=[(0,0),(0,3),(0,4),(3,3),(3,4),(4,4)]
def tabs(sh):
 return [(a,b,c,t)for (a,b) in C for c in range((4 if a!=b else 3)if a else 1) for t in ssyt(sh,(12-(3 if a else 0)-(3 if b else 0)+c,(3 if a else 0)-c,(3 if b else 0)-c,c))]
if __name__=='__main__':
 nt=0
 with open('tabs','w') as out:
  for sh in shapes(12,12,4):
   t=tabs(sh)
   if not t:continue
   print(sh,len(t));nt+=len(t)**2
   print(*sh,*([0]*(4-len(sh))),len(t),file=out)
   for a,b,c,v in t:print(a,b,c,*(v[j][i] if len(v[j])>i else 0 for i in range(4)for j in range(i+1,4)),file=out)
 print(nt)
