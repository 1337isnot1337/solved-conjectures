from shell21 import *
def seed(s):
 a=[set() for _ in range(24)]
 def join(i,j):
  a[i].add(j);a[j].add(i)
 join(0,1)
 for p,u in enumerate(lab):
  for i in u: join(i,p+5)
 for d,b in enumerate(s):
  for i in pairs[d]:join(21+d,i)
  for j in range(16):
   if (b>>j)&1:join(21+d,5+j)
 return a
def ok(s):
 a=seed(s)
 return all(len(a[i]&a[j])<=2-(i in a[j]) for i,j in combinations(range(24),2))
if __name__=='__main__':
 R=reps()
 print(len(R),sum(ok(s) for s in R))
 for i,s in enumerate(R):
  a=seed(s)
  codes=[sum(1<<j for j in row) for row in a]
  for x,y in combinations(range(24),2): assert (codes[x]&codes[y]).bit_count()<=2-int(y in a[x])
 print('verified')
