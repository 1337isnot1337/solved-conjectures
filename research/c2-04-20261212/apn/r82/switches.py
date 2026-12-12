from collections import Counter
for n,mod in ((6,0x43),(8,0x11b),(10,0x409),(12,0x1053)):
 q=1<<n
 def mul(a,b):
  p=0
  while b:
   if b&1:p^=a
   b>>=1;a<<=1
   if a&q:a^=mod
  return p
 squares=[mul(x,x) for x in range(q)]
 def trace(a):
  p=0
  for _ in range(n):p^=a;a=squares[a]
  assert p<=1
  return p
 def check(f):
  ws=[]
  for a in range(1,q):
   vec=[f[1<<i]^f[(1<<i)^a]^f[a]^f[0]for i in range(n)]
   pivots={}
   for x in vec:
    while x:
     idx=x.bit_length()-1
     if idx not in pivots:pivots[idx]=x;break
     x^=pivots[idx]
   if len(pivots)!=n-1:return None
   w=0
   for j in range(n):
    if j not in pivots or (w&pivots[j]).bit_count()%2:w|=1<<j
   ws.append(w)
  k=Counter(ws)
  def count(a):
   return sum(c for w,c in k.items()if (w&a).bit_count()%2==0)//3
  v=sum((count(1<<j)//2%2)<<j for j in range(n))
  print(n,v,k[v],Counter(k.values()),[count(1<<j)for j in range(n)],flush=True)
 g=[mul(x,squares[x])for x in range(q)]
 f=[g[x]^trace(mul(x,squares[squares[squares[x]]])) for x in range(q)]
 check(g);check(f)
