from pc0 import *
def descriptions(a,r,d):
 b={}
 for x,y in r:
  if d[x]!=5 or d[y]!=5 or not cert(a,x,y):continue
  for i in [x,y]:
   vals=tuple(sorted((int(triangle(a,j)),loss(a,i,j),sum((a[k]&a[j]).bit_count()-1 for k in bits(a[i]) if k!=j))for j in bits(a[i])))
   b[i]=vals
 return b
alltypes={}
for w,a,r,d in readfile():
 if w<=2.05:continue
 for p in descriptions(a,r,d).values():
  alltypes[p]=max(w,alltypes.get(p,0))
for i,(p,w) in enumerate(sorted(alltypes.items(),key=lambda t:-t[1])):
 print(i,w,' '.join(f'{l}-{c}'+('t'if t else '') for t,l,c in p))
