from prob import *
import itertools,random
@cache
def hyp(n,k,d):return tuple(comb(k,i)*comb(n-k,d-i)/comb(n,d)for i in range(min(d,k)+1))
@cache
def probpart(n,d,own):
 if not n:return (1.,)
 a=[0.]*(d+1)
 for j in range(3):
  k=(n+j)//3
  if own and not k:continue
  for i,p in enumerate(hyp(n-own,k-own,d)):
   a[i]+=(k/n if own else 1/3)*p
 return tuple(a)
def conv(a,b):
 c=[0.]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  if x:
   for j,y in enumerate(b):
    if y:c[i+j]+=x*y
 return c
@cache
def fail(s):
 a=(1.,)
 for group in s:
  a=conv(a,probpart(*group))
 return sum(a[(len(a)+1)//2:])
def mu(T,ns,detail=False):
 groups=[];i=0
 for n in ns:
  groups.append((n,((1<<n)-1)<<i));i+=n
 p=[fail(tuple(sorted((n,(g&t).bit_count(),int((g>>u)&1))for n,g in groups if g&t)))for u,t in enumerate(T)]
 return sum(p) if not detail else p
def tour(n,style):
 T=[set()for i in range(n)]
 for i in range(n):
  for j in range(i):
   v,w=i,j
   if style=='reg':
    if (i-j)*2>n:v,w=w,v
   elif isinstance(style,list):
    b=0
    for x in style:
     if b<=j<i<b+x and (i-j)*2>x:v,w=w,v
     b+=x
   elif random.random()<style:v,w=w,v
   T[v].add(w)
 return sortT(T)
def sortT(T):
 R=sorted(range(len(T)),key=lambda x:len(T[x]))
 return [sum(1<<i for i,x in enumerate(R) if x in T[y]) for y in R]
def best(T,k=2):
 n=len(T)
 return min((mu(T,ns),ns)for q in range(k)for pl in itertools.combinations(range(1,n),q)for ns in [tuple(y-x for x,y in zip((0,*pl),(*pl,n)))])
if __name__=='__main__':
 random.seed(321)
 for n in [7,10,15,19,23,27,33,45,55]:
  for s in ['reg',0,.1,.2,.4,.5,[7,8,n-15]]:
   T=tour(n,s)
   a,ab=best(T,2)
   if a>.88 or s=='reg':
    print(n,s, round(mu(T,(n,)),3),round(a,3),ab,[i.bit_count()for i in T][:14])
