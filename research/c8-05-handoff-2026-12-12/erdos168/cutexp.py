import sys,math
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "erdos-168-density"))
from check_bounded_runs import convergents
from check_large_digits import mixed,direct,labels
from bisect import bisect
from collections import defaultdict
unit=[(2,-1,-1),(-1,2,-1),(-1,-1,2)]
neg=[(-1,0,1),(1,-1,0),(0,1,-1)]
def add(a,b):
 return tuple(x+y for x,y in zip(a,b))
def rot(a,t):
 return (a[-t%3],a[(1-t)%3],a[(2-t)%3])
def sub(a,b):
 return tuple(x-y for x,y in zip(a,b))
def run(digits,k,check):
 ca=convergents(digits)
 (c,d),(p,q)=ca[-2:]
 assert (c+d)%3==0 and (p+q)%3
 r,s=3*p+c,3*q+d
 u,v=r+k*p,s+k*q
 tau=(u+v)%3
 sign=p*s-q*r
 L=lambda h:(p*h-int(sign*h>0))//q
 summ=[(0,0,0)]
 for h in range(v):
  summ.append(add(summ[-1],neg[(-h-L(h))%3]))
 base=summ[-1]
 h=0
 hori=[]
 idx=[defaultdict(list) for _ in range(3)]
 for i in range(2*p+7):
  while L(h+1)<=i:h+=1
  a=rot(summ[h+1],-tau)
  for m in range((v+h+1)%3):
   a=sub(a,neg[(-m-u-i)%3])
  hori.append(a)
  key=a[0]-a[-tau]
  val=a[tau]-a[0]
  t=idx[i%3][key]
  if not t or t[-1][0]<val:t.append((val,i))
 def vert(j,ires):
  a=add(base,sneg)
  a=add(a,unit[(j-u-ires)%3])
  for m in range(j%3):
   a=sub(a,neg[(-m-u-ires+j)%3])
  for y in (0,1,3):
   for x in range((u+ires-L(y-j))%3):
    a=sub(a,unit[(x-y-u-ires+j)%3])
    for lab in labels(x,y):
     a=add(a,unit[(lab-u-ires+j)%3])
  return a
 sneg=(0,0,0)
 mn=(10**20,)
 for j in range(1,2*q+4):
  sneg=add(sneg,neg[(j-L(-j))%3])
  for rem in range(3):
   a=vert(j,rem)
   if check and j<10:
    for i in range(rem,min(p+7,u),3):
     b=add(hori[i],a)
     z=mixed(tuple((x-b[0])//3 for x in b),tuple((x-u-i+j)%3 for x in labels(u+i,j)),((-tau)%3,))
     assert z==direct(u,v,i,j),(i,j,p,q,k,z,b)
   if j in (1,3):
    for i in range(rem,2*p+7,3):
     b=add(hori[i],a)
     z=mixed(tuple((x-b[0])//3 for x in b),tuple((x-u-i+j)%3 for x in labels(u+i,j)),((-tau)%3,))
     if z:
      mn=min(mn,(i*q+j*p,i,j,z,b))
      break
   else:
    t=idx[rem].get(a[-tau]-a[0],[])
    g=bisect(t,(a[0]-a[tau],10**10))
    if g<len(t):
     i=t[g][1]
     z=add(a,hori[i])
     assert z[0]==z[-tau]<z[tau]
     mn=min(mn,(i*q+j*p,i,j,1,z))
 if len(mn)==1:return ("none",)
 cost,i,j,sg,b=mn
 return (round((k+cost/(q*p)),5),round(((3-k)*p*q-cost)/(c*q),3),i,j,sg,b)
if __name__=='__main__':
 seed=[1,1,1,2,2,2]
 for a in [[1],[2],[9],[1,3,5],[3,3,5],[7,3,9],[12,3,12],[3,3,5,3,7],[1,3,2,3,3,3,4],[4,3,4,3,4],[2,3,3,3,4,3,5]]:
  n=seed+a
  print(a,convergents(n)[-1],*[run(n,k,a==[1]) for k in (1,2)],flush=True)
