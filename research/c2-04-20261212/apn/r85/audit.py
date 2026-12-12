"""Separate audit of the character argument, with direct input triples."""
from collections import defaultdict
from itertools import combinations
from math import isqrt

def run(n,pol):
 q=1<<n
 powers=[1]
 for i in range(1,q-1):
  x=powers[-1]*2
  powers.append(x^pol if x>=q else x)
 assert set(powers)==set(range(1,q))
 logs={x:j for j,x in enumerate(powers)}
 def mul(a,b):return powers[(logs[a]+logs[b])%(q-1)] if a and b else 0
 def inv(a):return powers[-logs[a]] if a else 0
 def sgn(a):
  x=a;t=a
  for _ in range(n-1):
   x=mul(x,x)
   t^=x
  return 1-2*t
 chi=[sgn(i)for i in range(q)]
 assert set(chi)=={-1,1}
 rows=defaultdict(set)
 for x in (0,1):
  for a,b in combinations(range(q),2):
   c=x^a^b
   if c<=b:continue
   g=inv(a)^inv(b)^inv(c)
   assert g!=inv(x)
   assert not ({a,b,c}&rows[x,g])
   rows[x,g].update([a,b,c])
 norms=[];bad=0
 for x in (0,1):
  for g in range(q):
   if g==inv(x):continue
   if x==0 and g>1:continue
   t=rows[x,g];a=b=0
   for z in range(q):
    r=1 if z in t else -1
    if not z or z==x or mul(g,z)==1:continue
    u=mul(x^z,g^inv(z))
    w=mul(z,inv(mul(x^z,1^mul(g,z))))
    assert u and inv(u)==w and (r==chi[w] or (u==1 and r==1))
    if r!=chi[w]:bad+=1
   if x:norms.append(len(t)//3)
 print(n,'min',len(rows[0,1])//3,min(norms),'minimizers',[g for g in range(q) if g!=1 and len(rows[1,g])==3*min(norms)][:12],'exceptions',bad)
 for g,first,z,h,last in ({5:[(3,(11,18,24),24,17,(3,21,23))],9:[(28,(98,402,497),98,336,(12,194,207))]}).get(n,[]):
  def block(t):return t[0]^t[1]^t[2]==1 and inv(t[0])^inv(t[1])^inv(t[2])==g
  assert block(first) and block(last)
  assert [(u,b)for u in first for b in range(q) if b!=1 and len(rows[1,b])==3*min(norms) and inv(u) in rows[1,b]]==[(z,h)]
  assert not set(last)&{mul(z,a)for a in rows[1,h]}
 for g in range(q):
  if g==1:continue
  r=sum(1<<a for a in rows[1,g])
  for y in {1,2,3,4,5,7,q-1}:
   for h in {0,2,inv(g),g,q-2}:
    if h==1:continue
    s=sum(1<<mul(y,a)for a in rows[1,h])
    if {1,inv(g)}-{0}=={y,mul(y,inv(h))}-{0}:continue
    assert q-2*(r^s).bit_count()<=isqrt(36*q)+20
for n,p in [(3,0xB),(5,0x25),(7,0x83),(9,0x211)]:run(n,p)
for odd in range(11,240,2):
 Q=1<<odd
 d=(Q-2*isqrt(Q)-2)//6
 assert (d-2)**2>2*Q+(isqrt(36*Q)+21)*d
