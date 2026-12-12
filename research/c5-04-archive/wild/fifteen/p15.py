from itertools import combinations,product
from collections import Counter
from math import comb as C
def rows(t):
 i=0;a=[];b=[]
 for sz in t:
  for j in range(sz):
   a.append((i+2*j,i+2*j+1))
   b.append((i+2*j+1,i+(2*j+2)%(2*sz)))
  i+=2*sz
 def gen(a):
  return [sum(1<<k for p in e for k in p) for e in combinations([p for p in a if 0 not in p],3)]
 x,y=gen(a),gen(b)
 def vals(x,y):return Counter((i&j).bit_count()for i,j in product(x,y))
 assert all(k&1==0 and k.bit_count()==6 for k in x+y)
 f=vals(x,x);g=vals(x,y)
 return [15*(f[k]+14*g[k])/(5005*C(6,k)*C(9,6-k))for k in range(7)]
types=[(8,),(6,2),(4,4),(4,2,2),(3,5)]
if __name__=='__main__':
 for a in types:print(a,*[round(x,6)for x in rows(a)])
