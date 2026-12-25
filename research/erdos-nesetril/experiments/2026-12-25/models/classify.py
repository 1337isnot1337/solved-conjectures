from profiles import *
def triangle(a,v):return any(a[v]&a[x] for x in bits(a[v]))
def rich(a,x,y):
 return max((a[x]&a[j]).bit_count() for j in bits(a[y]) if j!=x)
def score(a,x,y):
 return min(rich(a,x,y),rich(a,y,x))
m={}
for w,a,r,d in readfile():
 k=max(score(a,x,y) for (x,y) in r if d[x]==d[y]==5)
 m[k]=max(w,m.get(k,0))
print(m)
