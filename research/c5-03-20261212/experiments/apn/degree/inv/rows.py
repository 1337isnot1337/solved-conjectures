from itertools import combinations
import sys,time
def subs(x):
 i=x
 while True:
  yield i
  if i==0:return
  i=(i-1)&x
def flags(n,k):
 for I in combinations(range(n),k):
  yield sum(1<<i for i in I)

def rows(n,k):
 N=(1<<n)-1
 R={}
 for l in subs(k):
  y=(k+l)%N
  if y.bit_count()!=k.bit_count():continue
  for i in range(n):
   s=1<<i
   if y&s:continue
   val=1<<(y|s)
   for u in subs(l):
    for v in [s,-s,0,-2*s]:
     e=(2*u+v)%N
     if not e:continue
     j=min(e,N-e)
     R[j]=R.get(j,0)^val
 return {e: x for e,x in sorted(R.items()) if x}
def display(x):
 return '+'.join(str(i) for i in range(x.bit_length()) if x>>i&1)
if __name__=='__main__':
 n=int(sys.argv[1])
 for k in [int(s,0) for s in sys.argv[2:]]:
  print(bin(k))
  R=rows(n,k)
  print(' '.join(str(r)+':'+display(x) for r,x in R.items() if x.bit_count()<=3)[:750])
