from marker_check import bits,downsets,cross,verify
from itertools import permutations
from math import comb
def compress(f,i,j):
 return {((s^j)|i) if s&j and not s&i and ((s^j)|i)not in f else s for s in f}
def star(f,i,order):
 for j in order:
  f=compress(f,i,j)
 return f,{s for s in f if not s&i}
def bad(f):
 return next(((s,t) for s in f for t in f if s.bit_count()+2<=t.bit_count() and not any(s|x in f for x in bits(t&~s))),None)
def ranks(f):return tuple(sum(s.bit_count()==j for s in f)for j in range(max(s.bit_count()for s in f)+1))
def fmt(f):
 return ' '.join(''.join(str(i.bit_length()) for i in bits(t)) for t in f if all(t&s!=t or s==t for s in f))
def test(f,n,allorders=False):
 points=list(bits((1<<n)-1))
 for i in (points if allorders else [1]):
  for order in (permutations([j for j in points if i!=j]) if allorders else (points[1:],)):
   h,g=star(f,i,order)
   if any(s|i not in h and s.bit_count()<=max(x.bit_count() for x in f)-2 for s in g):continue
   if not bad(g):return
 return '2aug',fmt(f),fmt(h),fmt(g),bad(g),ranks(f),ranks(g)
if __name__=='__main__':
 for n in range(3,6):
  a=b=0
  for f in downsets(n):
   if not f or not cross(f,f,2):continue
   x=test(f,n)
   if x:
    if a==0:print(n,'first single',x)
    a+=1
    y=test(f,n,True)
    if y:
     b+=1
     if b==1:print(n,'first all',y)
  print(n,'bad single',a,'all',b,flush=True)
