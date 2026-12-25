from severe import *
def cert(a,x,y):
 b=bits(a[y]^(1<<x))
 c=bits(a[x]^(1<<y))
 return not triangle(a,x) and not triangle(a,y) and any((a[x]&a[z]).bit_count()>=4 for z in b)and any((a[y]&a[z]).bit_count()>=4 for z in c) and any((a[x]&a[z]&a[t]).bit_count()>=3 for z,t in itertools.combinations(b,2))
if __name__=='__main__':
 q={}
 for w,a,r,d in readfile():
  if w<=2.05:continue
  c=[(x,y) for x,y in r if d[x]==d[y]==5 and cert(a,x,y)]
  z=[(x,y) for x,y in c if any(triangle(a,i) for i in bits(a[x]))or any(triangle(a,i)for i in bits(a[y]))]
  q[len(c),len(z)]=max(q.get((len(c),len(z)),0),w)
 print(q)
