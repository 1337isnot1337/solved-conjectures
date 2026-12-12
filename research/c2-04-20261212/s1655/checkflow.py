from itertools import product,permutations
def solve(s,d,h):
 r=2*h
 p=[(r+e+t)//2 for e,t in zip(d,s)];q=[(r+e-t)//2 for e,t in zip(d,s)]
 assert sum(s)==0 and sum(p)==sum(q)
 out=[]
 for x in [-1,0,1]:
  if not x and False:continue
  C=[[(h+x if (i+1)%3==j else h-x) if j!=i else 0 for j in range(3)] for i in range(3)]
  if any(abs(p[i]-q[j])>C[i][k] for i,j,k in permutations(range(3))): continue
  assert all(p[i]+q[i]<=sum(p) for i in range(3)) and all(2*r-p[i]-q[i]<=3*r-sum(p) for i in range(3))
  out.append(x)
 return out
def test(r):
 c=n=m=0
 for a,b in product(range(-r,r+1),repeat=2):
  s=[a,b,-a-b]
  if abs(s[-1])>r:continue
  for d in product(*[[-1,1] if t%2 else [0] for t in s]):
   c+=1; x=solve(s,d,r//2)
   if not x:print('fail',s,d);return False
   if 0 not in x:
    n+=1
    assert all(v!=0 for v in s)
    assert any(abs(v)==r for v in s)
    assert max((r-abs(v))//2 for v in s)<=r//2-1
   m+=len(x)
 print(r,c,n,m)
if __name__=="__main__":
 for r in (4,6,8,10,12,14,16,18,20,30,50):test(r)
