from sforms import *
from collections import defaultdict
def elem(m):
 while m:
  b=m&-m
  yield b.bit_length()-1
  m-=b
def mask(u):return sum(1<<i for i in u)
def covers(E,n):
 N=[0]*n
 for i,j in E:N[i]|=1<<j;N[j]|=1<<i
 def rec(i,P,Q,R):
  if i==n:yield P,Q;return
  b=1<<i
  if not N[i]&P:yield from rec(i+1,P|b,Q,R)
  if not N[i]&Q:yield from rec(i+1,P,Q|b,R)
  if not N[i]&R:yield from rec(i+1,P,Q,R|b)
 return list(rec(0,0,0,0))
def gen(n,E,a,pairs,prt=0):
 V=range(n);N,R,U=chain(n,E)[1:4];D=[mask(r) for r in R]
 N=[mask(r) for r in N]
 assert all(j in r or j in U[i] or any(N[k]>>j&1 for k in U[i]) for i,r in enumerate(R) for j in V)
 S=D[:]
 for i,j in a:S[i]|=1<<j;S[j]|=1<<i
 Pset={p for p,q in pairs}
 assert all(w in Pset for w in S)
 T=defaultdict(list)
 for p in Pset:
  A=[0]
  for j in V:
   if not (S[j]&p or N[j]&~p):
    A+=[m|1<<j for m in A if not m&~(S[j]&~D[j])]
  for m in A:T[p].append((p,m))
 H={(S[i],-1-i):{(S[j],-1-j) for j in elem(N[i])} for i in V}
 for p,q in pairs:
  for t in T[p]:
   if t[1]&~q:continue
   for u in T[q]:
    if not u[1]&~p and not any(N[j]&u[1] for j in elem(t[1])):
      H.setdefault(t,set()).add(u)
   for j in elem(t[1]):
    if S[j]==q:H.setdefault(t,set()).add((q,-1-j));H[q,-1-j].add(t)
 def bad(t,B):
  p,m=t
  if m<0:
   v=-1-m
   return any(not any(b>=0 and b>>k&1 for q,b in B) for k in elem(S[v]&~D[v]))
  if any((S[j],-1-j) not in B for j in elem(m)):return True
  z=0
  for q,b in B:z|=b if b>=0 else N[-1-b]
  return p!=z
 while True:
  rm={t for t,B in H.items() if bad(t,B)}
  if not rm:break
  if any(t[1]<0 for t in rm):return 'required'
  H={t:B-rm for t,B in H.items() if t not in rm}
 def name(t):
  p,m=t
  return (str(m) if m<0 else ''.join('0123456789abcdefghi'[j] for j in elem(m)))+'/'+''.join('0123456789abcdefghi'[j] for j in elem(p))
 counts={}
 for x,y in refs(n,E):
  p,q=(S[x],-1-x),(S[y],-1-y)
  paths=[(f,g,h,w) for f in H[p] for g in H[f] for w in H[q] for h in H[w]&H[g]]
  counts[x,y]=len(paths)
  if prt and len(paths)<=5:
   for path in paths:print(x,y,*map(name,path))
 if prt:print('tot',len(H),sum(map(len,H.values()))//2,sorted(counts.items(),key=lambda k:k[1])[:6])
 return sorted(k for k,w in counts.items() if not w)
if __name__=='__main__':
 for n,E in [(15,Xcase()),(14,Xcase()[:-3]),(17,Xcase(False))]:
  p=covers(E,n)
  print(n,len(p))
  for a in forms(n,E):
   print(a,gen(n,E,a,p,True),flush=True)

