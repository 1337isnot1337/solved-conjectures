from math import comb,sqrt
import numpy as np, sys
name=sys.argv[1];n=int(sys.argv[2])
a=open(name).read().splitlines()
code=next(i for i,x in enumerate(a) if x.startswith('0.'))
x,y=[np.array(list(map(float,s[1:-1].split()))) for s in a[code+1:code+3]]
q=len(x)
l=np.array([list(map(float,s.strip(' []').split())) for s in a[code+3:code+3+q]])
x=np.floor(x*n-0.001).clip(0)/n
y=np.floor(y*n-0.001).clip(0)/n
l=np.floor((l*n-0.001).clip(0))/n
def gain(a,b,d):
 z=comb(a,2)*(q-a)*comb(b,2)*(q-b)
 return d*sqrt(x[a-1]*x[b-1]/(a*b)) + ((a-d)*(b-d)*d+comb(d,2)*(q-a-b+d))*sqrt(y[a-1]*y[b-1]/z) if z else d*sqrt(x[a-1]*x[b-1]/(a*b))
def parts(m,k,lb=1):
 if k<1 or m<lb:return
 for i in range(lb,m+1):
  yield [i-1]
  for u in parts(m-i,k-1,i):yield [i-1]+u
def check():
 f=[];e=[];w=[]
 for i in range(q):
  a=i+1
  h=max(sum(l[i,j] for j in p) for p in parts(q,a))
  f.append((x[i]+y[i]+h,i))
  for b in range(1,q+1):
   for d in range(max(1,a+b-q),min(a,b)+1):
    if a==b==d:continue
    r=gain(a,b,d);e.append((r+2*h,a,b,d));w.append((r+sqrt(l[i,b-1]*l[b-1,i]),a,b,d))
 print(max(f),max(e),min(w),sorted(w)[:7])
check()
for c in (x,y,l): print(np.rint(n*c).astype(int))
