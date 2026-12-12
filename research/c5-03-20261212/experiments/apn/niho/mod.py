from math import gcd
from collections import Counter
def field(m):
 q=1<<m;n=q+1;z=q*q-1
 for f in range(3,2*q*q,2):
  log=[-1]*(z+2);exp=[0]*z
  x=1
  for i in range(z):
   if log[x]>=0:break
   log[x]=i;exp[i]=x
   x<<=1
   if x>z:x^=z+1+f
  if i==z-1 and x==1 and exp[i]:break
 assert len(exp)==z
 B=[0]
 for i in range(1,n):
  b=log[exp[i*(q-1)]^exp[(n-i)*(q-1)]]
  assert b%n==0
  B.append(b//n)
 return n,B
def rank(rows,l):
 A={}
 for row in rows:
  while row:
   i=min(row)
   if i not in A:
    c=pow(row[i],-1,l)
    A[i]={j:a*c%l for j,a in row.items()}
    break
   x=row[i]
   for j,b in A[i].items():
    a=(row.get(j,0)-b*x)%l
    if a:row[j]=a
    elif j in row:del row[j]
 return len(A)
def check(n,B,l):
 b=[i%l for i in B]
 C=sum(i*i for i in b)%l
 M=[]
 seen={0}
 for i in range(1,n):
  if i in seen:continue
  col={}
  j=i;v=1
  while j not in col:
   col[j]=v;col[n-j]=v
   j=j*2%n;v=v*2%l
  seen.update(col)
  if v==1:M.append(col)
 rows=[]
 reps=[];seen={0}
 for i in range(1,n):
  if i in seen:continue
  reps.append(i)
  j=i
  while j not in seen:seen.update([j,n-j]);j=j*2%n
 R=sum(b)%l
 for i in [0]+reps:
  r={}
  for k,d in enumerate(M):
   a=(sum(b[(i-j)%n]*c for j,c in d.items())+b[i]*d.get(i,0))%l
   if a:r[k]=a
  rows.append(r)
 cr=rank(rows,l)
 ok=[]
 for e in range(1,n//2+1):
  if gcd(e*(e+1)*(e-1),n)>1:continue
  if any((sum(b[x]*b[e*(x-i)%n] for x in range(n))+b[i]*b[e*i%n]-(C if not i else 0))%l for i in [0]+reps):continue
  ok.append(e)
 print(n,l,'C',C,'dim',len(M),'null',len(M)-cr,'e',ok[:22],len(ok),flush=True)
for m,pr in [(4,[3]),(6,[7]),(8,[3,5]),(10,[31])]:
 n,b=field(m)
 for l in pr:check(n,b,l)
