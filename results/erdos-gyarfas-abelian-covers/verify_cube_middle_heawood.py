from itertools import permutations
P=range(7)
L=[{j,(j+1)%7,(j+3)%7} for j in P]
for p in P:
 for j in P:
  if p not in L[j]:continue
  count=0
  for q in permutations([x for x in P if x!=p],4):
   s=[next(k for k in P if a in L[k] and b in L[k]) for a,b in zip(q,q[1:]+q[:1])]
   if len(set(s))==4 and j not in s:
    count+=1
    if (p,j)==(0,0) and count==1:print(q,s)
  assert count>0,(p,j)
print('all 21 Heawood incidence flags have an avoiding 8-cycle')
