from collections import Counter
from functools import cache
import sys
def digits(w):
 while w:
  t=w&-w;yield t.bit_length()-1;w^=t
def make(xs):
 value=0
 for x in xs:value|=1<<x
 return value
class Mask:
 def __init__(self,m,b):
  self.m=m;self.n=m.bit_count();self.d=tuple(digits(m));self.max=self.d[-1];self.rev=make(b-1-x for x in self.d)
  self.cross=make(b+2*u-v for u in self.d for v in self.d if 0<=b+2*u-v<b)
  self.centers=tuple(2*u-b for u in self.d if 2*u>=b)
  self.forbid0=make(self.centers)
  self.omit=((1<<b)-1) & ~(m|make(2*u-v for u in self.d for v in self.d if v<u))
def interface(a,e,b):
 if a.m & e.cross or a.forbid0 & e.m:return None
 if e.omit and (not a.centers or a.centers[-1]<e.omit.bit_length()-1):return None
 forb=0
 for c in a.centers:forb |= e.rev>>(b-1-c)
 allows=((1<<b)-1)^forb
 for r in digits(e.omit):
  if not ((a.forbid0>>r)&allows):return None
 return allows
def load(path,b):
 norms=[]
 for line in open(path):
  w=line.split()
  if len(w)==4 and w[:2]==['mask',str(b)]:norms.append((int(w[2])<<64)+int(w[3]))
 allms=[Mask(v<<shift,b) for v in norms for shift in range(b-v.bit_length()+1)]
 return allms
def scan(path,b):
 allms=load(path,b);print('base',b,'counts',Counter(x.n for x in allms))
 dist=Counter();cross=[]
 from collections import defaultdict
 others=defaultdict(list)
 for n in {a.n for a in allms}:others[n]=[a for a in allms if a.n!=n]
 for a in allms:
  for e in others[a.n]:
   al=interface(a,e,b)
   if al is None:continue
   cross.append((a,e,al));dist[a.n,e.n]+=1
 print('crossing edges',dist)
 for a,e,al in cross:
  rev=interface(e,a,b)
  if rev is None:continue
  az=al&rev
  if all((p.forbid0>>r)&az for p,q in ((a,e),(e,a)) for r in digits(q.omit)):
   print('compatible pair',b,a.d,e.d,az,flush=True)
 return cross
if __name__=='__main__':scan(sys.argv[1],int(sys.argv[2]))
