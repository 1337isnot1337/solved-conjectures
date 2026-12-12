from itertools import combinations
def words(n,d=3):
 p=[-1]*n
 def rec():
  if -1 not in p:yield p;return
  i=p.index(-1)
  for j in range(i+d,n):
   if p[j]==-1:
    p[i]=j;p[j]=i;yield from rec();p[i]=p[j]=-1
 yield from rec()
def odd(p,par):
 n=len(p);left=set(range(par,n-par));cycles=[]
 for i in range(par,n-par):
  if i not in left:continue
  path=[];v=i
  while v in left:
   u=((v-par)^1)+par
   path.append((v,u)); left.remove(v);left.remove(u);v=p[u]
  if v==i and len(path)%2:cycles.append(path)
 return cycles
for n in range(8,19,2):
 for p in words(n):
  if odd(p,0) and odd(p,1):
   print('both',n,p,odd(p,0),odd(p,1));quit()
 print('none',n)
