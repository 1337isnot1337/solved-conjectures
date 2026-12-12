from functools import cache
def mex(z):
 i=0
 while i in z:i+=1
 return i
def norm(i,j,k):
 k=min(k,i,j)
 return min(i,j+2*k+3),min(j,i+2*k+3),k
@cache
def g(i,j,k):
 assert (i,j,k)==norm(i,j,k)
 vals={min(i,j),1 if i==1 else 2}
 for a in range(1,i,2):vals.add(g(*norm(a,j,k)))
 for b in range(2,j,2):vals.add(g(*norm(i,b,k)))
 for c in range(k):vals.add(g(*norm(i,j,c)))
 return mex(vals)
def T(i,k):
 k=min(i,k)
 j=i+2*k+3
 return g(i,j,k)if i%2==1 else g(j,i,k)
if __name__=='__main__':
 N=40
 print("A: ",[T(i,i)for i in range(1,N+1)])
 B={2}
 for k in range(18):
  vals=[T(i,k)for i in range(1,N+1)]
  r=mex(set(vals)|B)
  print(k,r,' '.join(f"{x:2}"for x in vals));B.add(r)
 print(g.cache_info())
