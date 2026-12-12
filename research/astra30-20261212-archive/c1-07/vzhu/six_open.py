"""Representative test graph, with all three types of internal neighbor set across two leaves."""
from itertools import product
from collections import Counter
U=[0,1,2]
A=[3,4,5]
B=[6,7,8]
b=9
C=[(list(range(i,i+3)),list(range(i+3,i+10))) for i in (10,20)]
S=list(range(30,38))
E=list(range(38,48))
W=B+[b]+S+E
n=48
G=[set() for _ in range(n)]
def join(v,w):
 for i,j in product(v,w):
  G[i].add(j); G[j].add(i)
join(U,W)
join(A,S+[b])
for i,(x,y) in enumerate(C):
 join(x,y);join(x+y,B+[b]);join(x,[30+4*i])
 for j in range(3):join(y[j*2:2*j+2],[31+4*i+j])
 join(x+y,E[3*i:3*i+3]+E[6:8])
def bans(q,i):return ({0} if i in W else set())|{q[j] for j in G[i] if q[j]>=0}
def legal(q,i,c):
 return q[i]<0 and c not in bans(q,i)
def move(q,i,c):
 assert 0<=c<6 and legal(q,i,c)
 out=q.copy();out[i]=c;return out
def fresh(q):return max(0,*q)+1
def moves(q):
 for i in range(n):
  if q[i]<0:
   bad=bans(q,i)
   for c in range(min(6,fresh(q)+1)):
    if c not in bad:yield i,c
seen=Counter()
def finish(q,p,why,secured=None):
 assert len(p)==3 and 0 in p and p<={0,*q[:3]}
 assert not p.intersection({q[i] for i in W})
 assert fresh(q)<=5
 if q[b]<0:assert p<=bans(q,b) and len(bans(q,b))<=4, (q,bans(q,b))
 pending=0
 for x,y in C:
  a={q[i] for i in x}&p;d={q[i] for i in y}&p
  fullx=all(q[i]>=0 for i in x);fully=all(q[i]>=0 for i in y)
  if secured is x:
   assert (fullx and a) or ((any(q[i]>=0 for i in x)) and d)
   assert G[x[0]]==G[x[1]]==G[x[2]]
   continue
  if (a or fullx) and (d or fully):continue
  assert len(a|d)<=1,(p,q,x,y)
  pending+=bool(a|d)
 assert pending<=2
 seen[why]+=1
start=[-1]*n
for i,c in moves(start):
 q=move(start,i,c)
 p=c if c and i not in W else fresh(q)
 v=next(v for v in U if q[v]<0 and v!=i)
 q=move(q,v,p if i not in U else fresh(q))
 if i in U and c:
  finish(q,{0,c,q[v]},'U+');continue
 for j,r in moves(q):
  t=move(q,j,r)
  if all(t[v]>=0 for v in U):
   t=move(t,b,fresh(t));pc=set(t[:3])
   if len(pc)==2:
    assert t.count(-1)==n-4
    seen['baseline']+=1
   else:finish(t,pc,'U0')
   continue
  danger=next(((x,y) for x,y in C if (i in x and j in x or i in y and j in y) and {c,r}=={0,p}),None)
  if danger:
   x,y=danger
   h=0 if i in x else fresh(t)
   t=move(t,next(l for l in x if t[l]<0),h)
   for l,a in moves(t):
    w=move(t,l,a);u=next(v for v in U if w[v]<0)
    cc=h if h and not (l in W and a==h) else fresh(w)
    w=move(w,u,cc)
    finish(w,{0,p,cc},'finish X' if i in x else 'secure X',x)
   continue
  d=fresh(t); t=move(t,next(v for v in U if t[v]<0),d)
  finish(t,{0,p,d},'two')
print(seen, sum(seen.values()))
