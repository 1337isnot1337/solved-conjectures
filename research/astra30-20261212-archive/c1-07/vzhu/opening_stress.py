from collections import Counter
from itertools import product
U=[0,1,2]
A=[3,4]
B=[5,6]
b=7
C=[(list(range(i,i+3)),list(range(i+3,i+10))) for i in (8,18)]
S=list(range(28,36))
E=list(range(36,48))
W=B+[b]+S+E
n=48
G=[set() for _ in range(n)]
def join(v,w):
 for i,j in product(v,w):
  G[i].add(j); G[j].add(i)
join(U,W)
join(A,S+[b])
for i,(x,y) in enumerate(C):
 join(x,y);join(x+y,B+[b]);join(x,[28+4*i])
 for j in range(3):join(y[j*2:2*j+2],[29+4*i+j])
 join(x+y,E[4*i:4*i+3]+E[8:10])
def legal(q,i,c):
 return q[i]<0 and (i not in W or c!=0) and all(q[j]!=c for j in G[i])
def move(q,i,c):
 assert legal(q,i,c)
 out=q.copy();out[i]=c;return out
def fresh(q):return max(0,*q)+1
def moves(q):
 for i in range(n):
  if q[i]<0:
   for c in range(fresh(q)+1):
    if legal(q,i,c):yield i,c
seen=Counter()
def finish(q,p,why):
 assert len(p)==3 and 0 in p and p<={0,*q[:3]}
 assert not p.intersection({q[i] for i in W})
 pending=0
 for x,y in C:
  a={q[i] for i in x}&p;d={q[i] for i in y}&p
  fullx=all(q[i]>=0 for i in x);fully=all(q[i]>=0 for i in y)
  if (a or fullx) and (d or fully):continue
  assert len(a|d)<=1,(p,q,x,y)
  pending+=bool(a|d)
 assert pending<=2
 assert n-q.count(-1)+2*(pending+1)<=24
 seen[why]+=1
def delay(q,y):
 for i in y:
  d=fresh(q);q=move(q,i,d)
  ended=all(q[j]>=0 for j in y)
  for j,c in moves(q):
   if not ended and j in W and c==d:continue
   t=move(q,j,c);v=next(v for v in U if t[v]<0)
   cc=fresh(t) if ended else d
   t=move(t,v,cc);finish(t,{0,1,cc},'delay')
  if ended:return
  # One allowed delay representative. Consume a fresh distant W vertex.
  w=next(x for x in W if legal(q,x,d));q=move(q,w,d)
start=[-1]*n
for i,c in moves(start):
 q=move(start,i,c);p=fresh(q);q=move(q,next(v for v in U if q[v]<0),p)
 if i in U and c:
  finish(q,{0,p,c},'U+');continue
 for j,r in moves(q):
  t=move(q,j,r);d=fresh(t)
  if all(t[v]>=0 for v in U):
   t=move(t,b,d);pc=set(t[:3])
   if len(pc)==2:
    assert t.count(-1)==n-4
    seen['baseline']+=1
   else:finish(t,pc,'U0')
   continue
  same=next((y for x,y in C+[(y,x) for x,y in C] if i in x and j in x and c==0 and r==p),None)
  if same is not None:
   delay(t,same);continue
  t=move(t,next(v for v in U if t[v]<0),d);finish(t,{0,p,d},'two')
print(seen)
