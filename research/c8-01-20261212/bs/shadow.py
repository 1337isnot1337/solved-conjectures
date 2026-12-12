import math
C=math.comb
def shadow(m,k):
 s=0
 while m:
  r=k
  while C(r+1,k)<=m:r+=1
  s+=C(r,k-1)
  m-=C(r,k)
  k-=1
 return s
def bad(d,k=2,r=7/6):
 p=d-k;V=C(d,p+1);U=C(d,p)
 cap=math.prod((k*r+i+1)/i for i in range(1,p+1))
 for n in range(math.ceil(V*1.7719),int(V*r*cap/U)+2):
  m=shadow(n,p+1)-1
  q=n/V*U/m
  if q>r: continue
  h=q**(-k)*(5**.5*q/(1+q))**d
  z=(math.log(h/(m/U)))
  if z<0:
   yield (d,n,m,round(m/U,4),round(q,4),round(h,4),round((m/U/h)**(1/d)*5**.5,4))
if __name__=='__main__':
 for d in range(13,60):
  a=list(bad(d))
  if a:print(d,len(a),max(a,key=lambda t:t[-1]),flush=True)
