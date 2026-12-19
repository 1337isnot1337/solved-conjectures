from functools import lru_cache
def times(a,b):
 c=[0]*(len(a)+len(b)-1)
 for j,x in enumerate(a):
  if x:
   for k,y in enumerate(b): c[k+j]+=x*y
 return c
def g(b,n):
 if b<0 or n<0:raise ValueError
 v=[1]+[0]*(n*b)
 for j in range(1,b+1):
  for k in range(j,n*b+1):v[k]+=v[k-j]
  for k in range(n*b,n+j-1,-1):v[k]-=v[k-j-n]
 return v
def bad(a):return next((k for k in range(1,(len(a)-1)//2+1)if a[k]<a[k-1]),None)
def sh(a,s):return [x+y for x,y in zip(a+[0]*s,[0]*s+a)]
def test():
 for m in range(2,11):
  print('m',m,flush=True)
  rfail=[];tfail=[]
  for j in range(1,30):
   a=g(m-1,m*j)
   ns=[]
   for l in range(j%2,j+1,2):
    b=sh(a,m*l)
    if bad(b):ns.append(l)
   if ns:
    rfail.append((j,ns))
    t=times(a,g(m-1,m*(j-1)))
    failure=[(l,k) for l in range(j%2,j+1,2)for k in range((j-1)%2,j,2) if bad(sh(sh(t,m*l),m*k))]
    if failure: tfail.append((j,failure[:3]))
  print(rfail[:7],len(rfail),tfail[:7],len(tfail),flush=True)
if __name__=='__main__':test()
