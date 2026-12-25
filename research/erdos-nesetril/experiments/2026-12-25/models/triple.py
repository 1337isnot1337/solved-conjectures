from profiles import *
def triangle(a,v):return any(a[v]&a[x] for x in bits(a[v]))
def special(a,x,z):
 if not triangle(a,z) or triangle(a,x) or a[x].bit_count()!=5:return 0
 b=a[x]^(1<<z)
 return sum((a[y]&b)==b for y in range(len(a)))>=3
def triple(a,x,z):
 if not special(a,x,z):return 0
 b=a[x]^(1<<z)
 others=[v for v in range(len(a)) if (a[v]&b)==b and v!=x]
 return any(i in bits(a[z]) and j in bits(a[z]&a[i])for p,q in itertools.permutations(others,2) for i in bits(a[p]&~b) for j in bits(a[q]&~b))
if __name__=='__main__':
 g={}
 for w,a,r,d in readfile():
  f=tuple(sorted(l for (x,y),l in r.items()if triple(a,x,y)or triple(a,y,x)))
  s=tuple(sorted(l for (x,y),l in r.items()if special(a,x,y)or special(a,y,x)))
  g[f,s]=max(g.get((f,s),0),w)
 print(len(g))
 for k,w in sorted(g.items(),key=lambda t:-t[1])[:25]:print(w,k)
