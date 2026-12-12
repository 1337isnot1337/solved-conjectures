from tube import *
def loadtypes(f):
 return [json.loads(s) for s in open(f)]
def shape(N,data,rad=.62,drift=1):
 K,B,L,Q,A,T=data
 assert B==2
 d={v*2:(max(0,v/N-.47)*drift/(N+.0001),rad) for v in range(1,N+1)if v not in A}
 d[2]=(0,0)
 for v,a,b in T:
  assert v%2==1 or v in d
  d[v]=(a/L+(b/Q)/(N+.0001),rad)
 assert len(d)==N-1
 return d
def gen(N,j,rec,r=.645,bud=200):
 K=rec[0]
 b=shape(N,rec,r)
 yield '0',b
 for q in (N,N-1,N-2):
  if q<=K:continue
  for h in (3,4,5,6,7,8,9,10,12):
   if q*h%2: continue
   if q not in (N,N-1) and h>5:continue
   y=b.copy();del y[2*q]
   y[q*h]=(.5*(h%2)+.275/(N+.0001),r)
   yield str(q)+'x'+str(h),y
if __name__=='__main__':
 data=loadtypes('tops')+loadtypes('tmres')[:7]
 for N in (69,86,70,87,71,88,72,89,73,90,74,91,75,92,76,93,77,94,78,95,79):
  for j,rec in enumerate(data):
   if N<rec[0]or N>=rec[0]+16:continue
   for mark,d in gen(N,j,rec):run(f'{N}S{j}_{mark}',N,d,bud=140)
