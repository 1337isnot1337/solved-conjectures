#!/usr/bin/env python3
from collections import Counter

def comps(m,r):
 if r==1: yield (m,);return
 for x in range(1,m-r+2):
  for t in comps(m-x,r-1):yield (x,)+t

def profiles(n,ks,g):
 p=0; runs=[]; starts=[]; free={}
 for i,(k,q) in enumerate(zip(ks,g)):
  starts.extend(p+2*j for j in range(k))
  runs.append(tuple(range(p,p+2*k+2)))
  free[p+1]=free[p+2*k]=i
  free.update((j,-1) for j in range(p+2*k+2,p+2*k+2+q));p+=2*k+2+q
 assert p==n
 return tuple(starts),free

def scaffold(n,starts,used,new):
 # Compress only known internally disjoint paths, and retain their exact expansions.
 adj=[[] for _ in range(n+2*len(used))]
 edges={}
 fresh=len(adj)
 def add(x,y,w):
  nonlocal fresh
  assert x!=y and (x,y) not in edges
  p=[x,*range(fresh,fresh+w-1),y]
  fresh+=w-1
  edges[x,y]=p;edges[y,x]=p[::-1]
  adj[x].append((y,w));adj[y].append((x,w))
 for i in range(n):add(i,(i+1)%n,1)
 seen={frozenset(z) for z in used}
 for s in starts:
  if frozenset((s,(s+3)%n)) not in seen:add(s,(s+3)%n,3)
 for i,(u,v) in enumerate(used):
  add(u,n+2*i,1);add(n+2*i,n+2*i+1,1);add(n+2*i+1,v,1)
 for a,b,w in new:add(a,b,w)
 allowed={1<<i for i in range(2,fresh.bit_length())}
 def cycle(a,b,w):
  def visit(q,seen,l):
   v=q[-1]
   if v==b:return q if l in allowed else None
   if l>=max(allowed):return None
   for v2,c in adj[v]:
    if (seen>>v2)&1 or (v==a and v2==b):continue
    if (ans:=visit(q+[v2],seen|1<<v2,l+c)) is not None:return ans
   return None
  q=visit([a],1<<a,w)
  if q is None:return None
  q.append(a);expanded=[a]
  for x,y in zip(q,q[1:]):expanded.extend(edges[x,y][1:])
  assert expanded[0]==expanded[-1]
  L=len(expanded)-1
  assert L in allowed and len(set(expanded[:-1]))==L
  return L
 for z in new:
  if (w:=cycle(*z)) is not None:return w
 return None

def check(n,ks,g,tally,lengths):
 starts,free=profiles(n,ks,g)
 c=lambda a,b,ds:any((a-b+d)%n==0 or (a-b-d)%n==0 for d in ds)
 five=(1,5);seven=(3,7);nine=(1,5,9)
 for u in starts:
  v=(u+3)%n
  # Consider both physical orientations, independently of parity of the chosen origin.
  for u1,v1 in ((u,v),(v,u)):
   xs=[x for x in free if c(x,v1,five)]
   ys=[y for y in free if c(u1,y,seven)]
   for x in xs:
    for y in ys:
     if not c(x,y,nine):continue
     forced=scaffold(n,starts,[(u1,v1)],[(x,n,3),(n+1,y,5)])
     assert forced is not None,(n,ks,g,u1,v1,x,y)
     tally[1]+=1;lengths[forced]+=1
   for p0 in starts:
    if p0==u:continue
    q0=(p0+3)%n
    p,q=(p0,q0) if (p0-u1)%2==0 else (q0,p0)
    if not c(u1,q,five):continue
    for x in xs:
     if not c(x,q,seven):continue
     for y in ys:
      if not c(p,y,five) or not c(x,y,nine):continue
      forced=scaffold(n,starts,[(u1,v1),(p,q)],[(x,n,3),(n+1,n+2,1),(n+3,y,3)])
      assert forced is not None,(n,ks,g,u1,v1,p,q,x,y)
      tally[2]+=1;lengths[forced]+=1

def main():
 bound={12:(136,96),20:(248,340),24:(4520,3352)}
 for n in bound:
  P=1<<n.bit_length()
  m=P//4-1;r=n//2-P//4
  tally=Counter();lengths=Counter()
  for ks in comps(m,r):
   for a in range(r):
    for b in range(a,r):
     g=tuple(int(a==j)+int(b==j) for j in range(r))
     check(n,ks,g,tally,lengths)
  assert (tally[1],tally[2])==bound[n],(n,tally)
  print(n,dict(tally),"physical cycle lengths",dict(sorted(lengths.items())))

if __name__=='__main__':main()
