from functools import lru_cache
@lru_cache(None)
def P(a,b,c):
 if min(a,c)<=3 or b<=2:
  return b==2 and c==3
 return not (
  any(P(v,min(b,2*v),min(c,v+min(b,2*v)))for v in range(5,a,4)) or
  any(P(min(a,c+v),v,min(c,a+v)) for v in range(6,b,4)) or
  any(P(min(a,v+min(b,2*v)),min(b,2*v),v)for v in range(7,c,4)))
edges={(i,j):k for i,j,k in (map(int,line.split())for line in open('pairs'))}
n=70;co=0
for x in range(1,n+1,2):
 for y in range(2,n+1,2):
  a=2*x+3;c=2*y+3
  if max(a,c)>=3*min(a,c):continue
  hits=[k for k in range(0,min(x,y)+1)if abs(a-c)<4*k+6 and P(a,4*k+6,c)]
  e=edges.get(tuple(sorted((x,y))))
  assert hits==([]if e is None else [e]),((x,y),hits,e)
  co+=1
print(P.cache_info(),co)
