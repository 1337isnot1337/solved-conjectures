from pc0 import *
def patterns(a,z,y):
 N=bits(a[z])
 cand=[]
 for p in itertools.permutations([x for x in N if x!=y]):
  A=(y,*p)
  use=tuple(sorted((sum(1<<i for i,u in enumerate(A) if a[u]>>q&1) for q in range(len(a))if q!=z and (a[q]&a[z]).bit_count()>=2),reverse=True))
  mark=sum(1<<i for i,u in enumerate(A)if triangle(a,u))
  cand.append((use,mark))
 return max(cand)
seen={}
for w,a,r,d in readfile():
 if w<=2.05:continue
 for z,y in r:
  if d[z]==d[y]==5 and cert(a,z,y):
   key=tuple(sorted([patterns(a,z,y),patterns(a,y,z)]))
   seen[key]=max(w,seen.get(key,0))
for k,w in sorted(seen.items(),key=lambda t:-t[1]):print(w,k)
