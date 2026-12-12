import json,sys,os,math
from farey import speed
from fractions import Fraction as F
def run(tag,n,box,eps=.0001,bud=150):
 assert len(box)==n-1
 print(tag,len(box),n+eps,bud,' '.join(f'{i} {x:.14g} {r:.10g}'for i,(x,r)in sorted(box.items())))
def mv(N,T,top=2,rad=.5,wide=0):
 h=N+1e-4
 X=speed(N,T)
 assert len(X)==N-1
 if T=='M':
  beta={1.5:.4,4.5:0,6:.5,12:.5,24:.5,8:-1.24,32:-.86,64:.9}
 else:
  beta={1.5:.4,2.5:.5,4.5:.0,6:.5,12:.5,24:.5,30:.5,4:-1.3,16:-1.45,40:-1.0,80:.9}
 if top!=2:
  assert top%2==0 or N%2==0
  del X[N]
  X[top*N//2]=.5*(top%2)
 box={}
 for v,x in X.items():
  if v in beta:y=beta[v];r=rad
  elif v==1:y=r=0
  elif v>N:y=.45;r=rad
  elif wide:y=0;r=rad
  else:y=max(0,v/N-.47);r=rad
  box[int(2*v)]=(x+y/h,r)
 return box
def seed(n):
 b=json.load(open(f'0{n}.json'))['runners'];x=float(F(b[0][1]))/b[0][0]
 return {i:((float(F(j))-x*i)%1,0)for i,j in b}
if __name__=='__main__':
 for n in (65,67,79,80,82,83):
  run('ref'+str(n),n+1,seed(n))
 for N in range(59,97):
  for T in ('M','V'):
   if T=='V'and N<80:continue
   for j in (2,5,6):
    if j%2 and N%2:continue
    for r in (.3,.65):
     run(f'{N}{T}_{j}_{int(r*100)}',N,mv(N,T,j,r),bud=250)

