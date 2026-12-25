from profiles import *
def triangle(v,a):return any(a[v]&a[x] for x in bits(a[v]))
group={}
for w,a,r,d in readfile():
 t=sum(triangle(v,a) for v in d)
 zz=sorted((min(d[x],d[y]),l)for (x,y),l in r.items() if triangle(x,a) or triangle(y,a))
 group[tuple(l for _,l in zz)]=max(group.get(tuple(l for _,l in zz),0),w)
print(len(group))
for k,w in sorted(group.items(),key=lambda t:-t[1])[:25]:print(w,k)
