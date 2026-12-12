import json
from itertools import combinations
from collections import Counter
from functools import reduce
def rank(A):
 s={}
 for x in A:
  while x:
   k=x.bit_length()
   if k not in s:s[k]=x;break
   x^=s[k]
 return len(s)
def check(f):
 n=(len(f)-1).bit_length()
 Q=1<<n
 def B(x,y): return f[x]^f[y]^f[0]^f[x^y]
 for x in range(1,Q):
  b=[B(x,1<<i)for i in range(n)]
  assert rank(b)==n-1
  for i in range(n):
   assert all(B(x,y^(1<<i))==B(x,y)^b[i]for y in range(1<<i))
 hist=Counter(B(i,j) for i,j in combinations(range(1,Q),2)if i^j>j)
 assert not hist[0] and len(hist)==Q-1
 v=sum((hist[1<<i]//2%2)<<i for i in range(n))
 assert all(t%4==1+2*((v&x).bit_count()%2) for x,t in hist.items())
 def maskrank(d):return rank([sum(((B(1<<i,1<<j)&d).bit_count()%2)<<j for j in range(n)) for i in range(n)])
 return v,maskrank(v),min(hist.values()),max(hist.values()),Counter(n-maskrank(d)for d in range(1,Q))
if __name__=='__main__':
 for f in open('../audit/q66'):
  print(check([int(x,16)for x in f.strip().strip(',').split(',')]))
 for i in json.load(open('gbapn.json'))['functions'][::32]:print(i['id'],check(i['sbox']))
