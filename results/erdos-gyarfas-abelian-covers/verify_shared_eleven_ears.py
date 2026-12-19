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

def scaffold(n,starts,used,new,wrap=None):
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
 if wrap is not None:
  u,sgn,y=wrap
  frame=[(u+sgn*z)%n for z in range(9)]
  core=frame+[n,frame[0]]
  exp=[core[0]]
  for v,w in zip(core,core[1:]):exp.extend(edges[v,w][1:])
  assert len(set(exp[:-1]))==len(exp)-1==12
  full={frozenset(e) for p in edges.values() for e in zip(p,p[1:])}
  frame=lambda q:(u+sgn*q)%n
  tail=edges[n+1,y]
  matched=[tuple(tail[i:i+2]) for i in range(0,len(tail),2)]
  matched.extend((frame(i),frame(i+1)) for i in list(range(9,18,2))+list(range(20,27,2)))
  central=frozenset(used[0])
  for j in starts:
   z=(j+3)%n
   if frozenset((j,z))!=central:matched.append(tuple(edges[j,z][1:-1]))
  flat=[v for a,b in matched for v in (a,b)]
  assert len(flat)==len(set(flat)) and set(flat)==set(range(fresh))-set(exp[:-1])
  assert all(frozenset(e) in full for e in matched)
  return 12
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


from itertools import combinations, permutations
import random

def check11(n,ks,g):
 starts,free=profiles(n,ks,g)
 tally=Counter(); misses={}
 def ok(a,b,i,j):
    z=(b-a)%n
    p=2*(j-i)+3
    return any(z in {d%n,(-d)%n} for d in range(p,0,-4))
 for k in range(1,4):
  for ix in combinations(range(1,4),k):
   for ss in permutations(starts,k):
    for parity in (0,1):
     pairs=[(s,(s+3)%n) if s%2==parity else ((s+3)%n,s) for s in ss]
     if not all(ok(u,q,i,j) for a,(i,(u,v)) in enumerate(zip(ix,pairs)) for j,(p,q) in list(zip(ix,pairs))[a+1:]):continue
     xs=[x for x in free if x%2==parity and all(ok(x,v,0,i) for i,(u,v) in zip(ix,pairs))]
     ys=[y for y in free if y%2!=parity and all(ok(u,y,i,4) for i,(u,v) in zip(ix,pairs))]
     for x in xs:
      for y in ys:
       if not ok(x,y,0,4):continue
       new=[(x,n,2*ix[0]+1)]
       new.extend((n+2*j+1,n+2*(j+1),2*(ix[j+1]-ix[j])-1) for j in range(k-1))
       new.append((n+2*k-1,y,2*(4-ix[-1])+1))
       L=scaffold(n,starts,pairs,new)
       if L is not None:
        tally[k,"dyadic"]+=1
        continue
       assert k==1 and ix in [(1,),(3,)],(n,ks,g,ix,pairs,x,y)
       U,V=pairs[0];X,Y=x,y
       if ix==(3,): U,V,X,Y=V,U,Y,X
       sign=1 if (V-U)%n==3 else -1
       def norm(z):return ((z-U)*sign)%n
       if (norm(X),norm(Y))==(n-2,1):
        assert (1<<n.bit_length())-n==4 and free[X]==-1 and free[(U-sign)%n]==-1
        assert frozenset(((U+2*sign)%n,(U+5*sign)%n)) in {frozenset((z,(z+3)%n)) for z in starts}
        tally[k,"adjacent-shared exception"]+=1
       else:
        assert (n,norm(X),norm(Y))==(28,8,19),(ks,g,ix,pairs,x,y)
        assert scaffold(n,starts,[(U,V)],[(X,n,3),(n+1,Y,7)],wrap=(U,sign,Y))==12
        tally[k,"shorter conformal"]+=1
 return tally,misses

def uniform_offsets():
 # Normalize slot 1 to source 0, sink 3. This is a nonmodular position check.
 expected={
  (1,2):{(-2,2,5,-5),(-2,8,5,1),(-2,2,5,9),(8,-2,1,5)},
  (1,3):{(-2,-4,-7,-9),(-2,-4,-7,1),(-2,-10,-7,-5),(-2,10,7,5),(8,10,7,5),(-2,4,7,9)},
  (1,2,3):{(-2,2,5,4,7,9)},
 }
 def valid(a,b,i,j):
  d=abs(a-b);p=2*(j-i)+3
  return d<=p and d%4==p%4
 for ix,want in expected.items():
  have=set()
  for x in (-2,8):
   for y in (-9,-5,-1,1,5,9):
    if not valid(x,y,0,4):continue
    def add(C):
     if len(C)==len(ix):
      flat=[x,y,*[z for p in C for z in p]]
      if len(set(flat))!=len(flat):return
      if ix[-1]==3:
       p,q=C[-1]
       if (p-q)*(y-q)//3 not in (-2,8):return
      have.add(tuple([x,*[z for p in C[1:] for z in p],y]));return
     j=len(C)
     for q in range(-10,11):
      for p in (q-3,q+3):
       if not valid(x,q,0,ix[j]) or not valid(p,y,ix[j],4):continue
       if all(valid(u,q,ix[i],ix[j]) for i,(u,v) in enumerate(C)):
        add(C+[(p,q)])
    add([(0,3)])
  assert have==want,(ix,have,want)
 print("Nonmodular overlap tuples exactly match the displayed table.")

def main():
 uniform_offsets()
 rng=random.Random(296)
 for n in (12,20,24,28):
  P=1<<n.bit_length();m=P//4-1;r=n//2-P//4
  tally=Counter()
  for ks in comps(m,r):
   for a in range(r):
    for b in range(a,r):
     g=tuple(int(a==j)+int(b==j) for j in range(r))
     t,_=check11(n,ks,g);tally.update(t)
  expected={12:(1264,0,8),20:(2948,0,0),24:(41544,0,0),28:(29232,48,24)}[n]
  measured=tuple(sum(v for (k,q),v in tally.items() if q==kind)
                 for kind in ("dyadic","shorter conformal","adjacent-shared exception"))
  assert measured==expected,(n,tally,measured)
  print(n,dict(tally),sum(tally.values()),flush=True)
main()
