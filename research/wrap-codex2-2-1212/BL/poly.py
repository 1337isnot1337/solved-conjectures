from itertools import combinations,product
def info(F,n,j=None):
 m=n//2 if j is None else j
 e=[sum(1<<i for i in p) for p in combinations(range(n),m)]
 V=(1<<n)-1
 e=[u for u in e if not any(not (u&f) or (u&f)==f for f in F)]
 A={}
 for v in e:
  for f in F:A.setdefault((f,v&~f),[]).append(v)
 # nullspace mod 1000003
 P=1000003
 D={}
 for l in A.values():
  row=dict.fromkeys(l,1)
  while row:
   i=min(row)
   if i not in D:
    z=pow(row[i],-1,P)
    D[i]={k:z*a%P for k,a in row.items()};break
   x=row[i]
   for k,y in D[i].items():
    a=(row.get(k,0)-x*y)%P
    if not a: row.pop(k,None)
    else:row[k]=a
 return (len(e),len(e)-len(D))
G=[7,120,6+24,6+96,5+40,5+80,3+72,3+48]
M=[39,71,106,43,78,114,83,54,27,30]
for F,n in [(G,7),(G[1:],7),(M,7),([7,11,19,29,30],5)]:
 print(F,info(F,n))
