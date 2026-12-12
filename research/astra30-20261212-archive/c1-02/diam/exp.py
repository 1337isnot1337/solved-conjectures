from math import isqrt
def prime(n):
 return n>1 and all(n%i for i in range(2,1+isqrt(n)))
def norm(n):
 if n<0:return False
 if n==0:return True
 p=2
 while p*p<=n:
  c=0
  while n%p==0:n//=p;c+=1
  if c%2 and p%3==2:return False
  p+=1
 return n%3!=2
best=0
cnt=0
for a in range(4,3001):
 for b in range(1,min(7,isqrt(a//3)+1)):
  p=3*a*a-b*b
  if not prime(p):continue
  cnt+=1
  gap=0
  for s in range(1,21):
   n=3*a+s
   if (2*s+1)>n//2 or n*n-(2*s+1)*n+(2*s+1)**2-3*p>=0 or any(norm(n*n-c*n+c*c-3*p) for c in range(2*s+1)):break
   gap=s
  if gap>best:
   print('record',a,b,p,'min',3*a-2,'excluded',gap,flush=True);best=gap
  if p<=1200:print('small',a,b,p,gap)
print('families',cnt)
