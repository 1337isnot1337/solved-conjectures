from itertools import combinations,product
from math import isqrt,gcd
def det(A):
 if len(A)==1:return A[0][0]
 return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in A[1:]])for j,x in enumerate(A[0]))
def wedge(a,b,c):
 h=[a,b,c];return [[0 if i==j else (-1)**(i+j+(i>j))*det([[r[l]for l in range(5)if l not in(i,j)]for r in h])for j in range(5)]for i in range(5)]
def lin(v):
 x,y,z=v[:5],v[5:10],v[10:15]
 return wedge(x,y,z)
def vectors(W,B):
 d,i,j=max((abs(W[i][j]),i,j)for i in range(5)for j in range(i))
 d=W[i][j];m=isqrt(int(B))
 for a in range(1,m+1):
  z=isqrt(int(B)-a*a)
  for b in range(-z,z+1):
   if b==0 or abs(b)==a:continue
   x=[abs(b*p-a*q) for p,q in zip(W[i],W[j])]
   if any(y%d for y in x):continue
   r=tuple(sorted(y//abs(d)for y in x))
   if not r[0] or any(r[l]==r[l-1]for l in range(1,5))or sum(r)<=100 or gcd(*r)>1 or sum(t*t for t in r)>B:continue
   yield r
if __name__=='__main__':
 s=set();s2=set()
 for line in open('prefix3'):
  v=line.split()
  W=lin(list(map(int,v[:15])))
  g=set(vectors(W,float(v[-1])+1))
  h={x for x in g if all(gcd(*(x[:j]+x[j+1:]))==1 for j in range(5))}
  if g:print(' '.join(v[:15]),v[-1],len(g),len(h),min(g))
  s|=g;s2|=h
 print('total',len(s),len(s2));print(sorted(s2)[:12])
 open('candidates','w').writelines(' '.join(map(str,r))+'\n' for r in sorted(s2))
