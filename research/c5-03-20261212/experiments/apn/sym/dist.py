from collections import Counter,deque
def distances(n,d):
 m=2**n-1
 c=[(v<<i)%m for v in (1,d) for i in range(n)]
 queue=deque([0]);L=[0]+[999]*(m-1)
 while queue:
  i=queue.popleft()
  for j in c:
   x=(i+j)%m
   if L[x]==999:L[x]=1+L[i];queue.append(x)
 a=min((m-x*d%m).bit_count()+x.bit_count() for x in range(1,m))
 l=max(L[x]+L[-x] for x in range(1,m))
 print(n,d,'a',a,'max',max(L),'bd',l,'gap',n-l,'c',Counter(L)[max(L)])
for s in open("sd.log"):
 n,d=map(int,s.split()[:2]);distances(n,d)
