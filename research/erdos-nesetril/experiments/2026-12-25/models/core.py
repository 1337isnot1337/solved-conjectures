from profiles import *
from fractions import Fraction as F
def core(a,red):
 edges=[(x,y) for x in range(len(a)) for y in bits(a[x]) if y>x]
 loss={}
 for x,y in edges:
  S=(a[x]|a[y])^((1<<x)|(1<<y))
  loss[x,y]=5*(a[x]&a[y]).bit_count()+sum((S&a[z]).bit_count() for z in bits(S))//2
 while 1:
  high=[e for e in loss if loss[e]>=10]
  if not high:break
  for x,y in high:
   del loss[x,y]
   if (x,y)in red or (y,x)in red:return F(0),[]
   for i,j in loss:
    if (a[x]|a[y])&((1<<i)|(1<<j)):loss[i,j]+=1
 l=sorted(loss[min(x,y),max(x,y)] for x,y in red)
 return sum(F(3,17+3*z) for z in l),l
if __name__=='__main__':
 result={}
 for w,a,r,d in readfile():
  s,l=core(a,r)
  result[s]=l
 print(len(result))
 for s in sorted(result,reverse=True)[:12]:print(round(float(s),6),result[s])
