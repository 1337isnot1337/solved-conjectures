from pair import *
def fail(b,n,ss,dk):
 a=g(b,n)
 for s in ss:
  for k in range(len(a)//2+dk//2,(len(a)+s-1)//2+1):
   if a[k]+a[k-s]<a[k-dk]+(a[k-s-dk]if k>=s+dk else 0):return s,k
def sweep():
 for m in range(4,10):
  b=m-1
  print(m,[(j,f)for j in range(1,80) if (f:=fail(b,m*j,range(m*(j%2),m*j+1,m*2),2 if m==5 and not j%2 else 1))][:7],flush=True)
if __name__=='__main__':sweep()
