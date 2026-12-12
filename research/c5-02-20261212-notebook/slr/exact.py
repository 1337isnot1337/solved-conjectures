import itertools,json,sys
from fractions import Fraction as F
def dist_at(speeds,nums,D,t):
 a,b=t.numerator,t.denominator
 m=b*D
 z=[(a*v*D+b*s)%m for v,s in zip(speeds,nums)]
 return F(min(min(u,m-u)for u in z),m)
def exact(vs,ds,D,U):
 # Build 3 periods of sorted centers. For a pair of neighboring distinct
 # centers we use both maximum right reach and minimum left reach at U.
 raw=sorted((F((k*D-d)%(D*v),v),v)for v,d in zip(vs,ds) for k in range(v))
 arr=[(c-D,v)for c,v in raw]+raw+[(c+D,v)for c,v in raw]
 m=len(raw)
 for it in range(12):
  r={v:U*D/v for v in vs}
  start=[];p=None
  for c,v in reversed(arr[m:]):
   cur=(c-r[v],c,v)
   if p is None or cur<p:p=cur
   start.append(p)
  p=None;worst=0
  for i,(c,v) in enumerate(arr[:2*m]):
   cur=(c+r[v],c,v)
   if p is None or cur>p:p=cur
   if i<m or c==arr[i+1][0]:continue
   e,x,w=p;s,y,z=start[3*m-i-2]
   assert e>=s,(it,U,e,s,c)
   val=(y-x)*w*z/((w+z)*D)
   if val>worst:worst=val;t=(w*x+z*y)/((w+z)*D)%1
  if dist_at(vs,ds,D,t)==worst:return worst,t
  assert worst<U
  U=worst
 raise RuntimeError
def endpoints(vs,ds,D,U):
 # At every right endpoint an arc which starts strictly before
 # and ends strictly after certifies that no gap follows.
 p,q=U.numerator,U.denominator
 count=0
 for v,d in zip(vs,ds):
  m=v*q*D
  for i in range(v):
   a=q*(i*D-d)+p*D
   for w,b in zip(vs,ds):
    delta=(w*a+q*b*v)%m
    if min(delta,m-delta)<v*D*p:break
   else:raise ValueError((v,i))
   count+=1
 return count
if __name__=='__main__':
 for src in sys.argv[1:]:
  p=json.load(open(src));vs=p["speeds"];ds=p['shift_num'];D=p['shift_den'];n=p['n']
  assert n==len(vs)==len(ds)==len(set(vs)) and min(vs)>0 and min(ds)>=0 and max(ds)<D
  C=endpoints(vs,ds,D,F(1,n+1))
  w,t=exact(vs,ds,D,F(1,n+1))
  print(src,n,C,'gamma',w,'reciprocal',float(1/w),'time',t,'margin',F(1,n+1)-w,flush=True)
