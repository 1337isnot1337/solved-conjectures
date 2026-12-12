from two import *
m=[]
for d in range(1,11):
 for k in range(3,11,2):
  for l in range(3,11,2):
   if not valid({0:[k],d:[l]}):m.append((d,k,l))
C=[]
for k in range(3,11,2):
 a=0
 for d,u,v in m:
  if u==k:a|=1<<(4*d+(v-3)//2)
 C.append(a)
@cache
def cnt(x):
 if not x:return (1,)
 j=(x&-x).bit_length()-1
 a=cnt(x^(1<<j)); b=cnt((x^(1<<j))&~(C[j%4]<<(4*(j//4))))
 y=list(a)+[0]*max(0,len(b)+1-len(a))
 for t,z in enumerate(b,1):y[t]+=z
 return tuple(y)
print(cnt((1<<44)-1),cnt.cache_info())
