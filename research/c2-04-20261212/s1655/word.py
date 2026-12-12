import itertools as it
def allwords(n):
 a=[-1]*n
 def generate(v):
  if v*2==n:
   yield tuple(a);return
  i=a.index(-1);a[i]=v
  for j in range(i+3,n):
   if a[j]==-1:
    a[j]=v
    yield from generate(v+1)
    a[j]=-1
  a[i]=-1
 yield from generate(0)
def val(a,circ=False):
 n=len(a)
 b=0
 for z in range(1<<(n//2-1)):
  s=[(z>>i)&1 for i in a]
  i=0;t=0
  while i<n-1:
   if s[i]!=s[i+1]:t+=1;i+=2
   else:i+=1
  if circ and i==n-1 and s[-1]!=s[0] and s[0]==s[1]:t+=1
  b=max(t,b)
  if b==n//2:break
 return b
if __name__=='__main__':
 for m in range(3,9):
  mi=m;ex=[]
  for a in allwords(2*m):
   v=val(a)
   if v<mi:mi=v;ex=[]
   if v==mi:ex.append(a)
  print(m,mi,len(ex),ex[:2],flush=True)
