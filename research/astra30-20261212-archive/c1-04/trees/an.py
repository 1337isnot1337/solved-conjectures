from collections import defaultdict,Counter
from itertools import combinations
from functools import cache
from operator import mul
from math import prod
import random,sys
rng=random.Random(783411)
r=[rng.getrandbits(77) for _ in range(45)]
mask=2**107-1
@cache
def parse(s):
 if isinstance(s,tuple):return s
 x=[];st=[]
 for c in s:
  if c=='(':st.append([])
  else:
   t=tuple(st.pop())
   if not st:return t
   st[-1].append(t)
@cache
def name(t):
 return '('+''.join(map(name,t))+')'
@cache
def sz(t):
 return 1+sum(map(sz,t))
def conv(f,g):
 a=[0]*(len(f)+len(g)-1)
 for i,x in enumerate(f):
  for j,y in enumerate(g):a[i+j]+=x*y
 return tuple(x&mask for x in a)
def phi(f):
 return sum(x*r[len(f)-i] for i,x in enumerate(f))&mask
@cache
def p(t):
 f=(1,)
 for a in t:f=conv(f,q(a))
 return f
@cache
def u(t):
 return phi(p(t))
@cache
def q(t):
 return (*p(t),u(t))
def val(f,g):
 return next((i for i,(x,y) in enumerate(zip(f,g)) if x!=y),999)
def desc(t):
 for a in t:
  yield a
  yield from desc(a)
def joined(t):
 return tuple(sorted((*t[0],*t[1:]),key=lambda x:(sz(x),x),reverse=True))
def features(t,v):
 n=sz(t);b=sz(t[0])
 m=sum(sz(a)==b for a in t)
 c=max([sz(a) for a in list(desc(t))[1:]],default=0)
 tt,tt2=Counter(t),Counter(v)
 unc=tuple(sorted((tt-tt2).elements(),key=sz,reverse=True))
 unc2=tuple(sorted((tt2-tt).elements(),key=sz,reverse=True))
 um=sz(unc[0])
 delta=val(p(t),p(v));rd=val(p(unc[0]),p(unc2[0]))
 d=val(p(joined(unc)),p(joined(unc2)))
 y=val(p(unc[1:]),p(unc2[1:]))
 return n,b,m,c,um,sz(unc),delta,rd,d,y,int(u(unc[0])==u(unc2[0])),int(u(unc[1:])==u(unc2[1:])), int(joined(unc)==joined(unc2))
def pairs():
 for l in open('enumpairs.txt'):
  if l.startswith("sample"):
   yield from combinations(map(parse,l.split()[5:]),2)
if __name__=='__main__':
 f=Counter();out=Counter()
 for s,v in pairs():
  n,b,m,c,um,z,d,a,g,h,ua,ub,e=features(s,v)
  assert u(s)!=u(v) and d>=n-b
  key=(m==1,um==b,ua,ub,e)
  f[key]+=1
  if out[key]<3:print(key,features(s,v),name(s),name(v));out[key]+=1
 print(f)
