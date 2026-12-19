from math import gcd
import sys,time
def run(n,k,cut=150000):
 h=n//2;m=2**(k-1); mask=(1<<n)-1; pos=(1<<(h+1))-2
 if h<m:return -1,None
 steps=0
 def ext(x,levels,aval):
  i=1<<x
  new=[levels[0]]
  for l in range(1,k):
   v=levels[l-1]
   add=[b|(((b<<x)|(b>>(n-x))|(b>>x)|(b<<(n-x)))&mask) for b in v if not b&i]
   if l==k-1:
    for b in add:
     aval &= b
   else:new.append(levels[l]+add)
  return new,aval
 def search(P,a,lv):
  nonlocal steps
  steps+=1
  if steps>cut:raise TimeoutError()
  if len(P)==m:return P
  while len(P)+a.bit_count()>=m:
   b=a&-a; x=b.bit_length()-1; a ^= b
   new,av=ext(x,lv,a)
   if len(P)+1+av.bit_count()>=m:
    r=search(P+[x],av,new)
    if r:return r
 for d in range(1,h+1):
  if n%d:continue
  avail=sum(1<<i for i in range(d+1,h+1) if gcd(i,n)>=d)
  lv,aval=ext(d,[[1]]+[[] for l in range(k-2)],avail)
  try:r=search([d],aval,lv)
  except TimeoutError:return steps,'cut'
  if r:return steps,r
 return steps,None
if __name__=='__main__':
 for k in range(3,7):
  for n in range(2**k+1,min(2**k+22,78),2):
   a,b=run(n,k,20000);print(n,k,a,b,flush=True)
   if b=='cut':break
