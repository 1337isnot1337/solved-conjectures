from itertools import product
def H(n,a):
 assert a[0]==n-1
 r=sum(a)-n*(n-1)//4 # fix
 r=sum(a)-(n*(n-1)+3)//4
 t=[1]+[0]*max(r,0)
 def mul(d,n):
  for _ in range(abs(n)):
   for i in (range(r,d-1,-1) if n>0 else range(d,r+1)):
    t[i]+=(-1 if n>0 else 1)*t[i-d]
 for j,w in enumerate(a,1):
  mul(j+1,w)
  mul(j-1,n-j-w)
  mul(j,j-n)
 mul(1,1)
 return t,r
for n in range(2,10):
 b=[];c=0
 for q in product(*(range(n-d+1)for d in range(2,n))):
  a=(n-1,)+q
  t,r=H(n,a)
  if min(t)<0:
   if len(b)<3:b.append((a,t))
   c+=1
 print(n,c,b,flush=True)
