from itertools import combinations,combinations_with_replacement,product,permutations
from collections import Counter
def inc(a,b): return max(a,b) in (1,2) and min(a,b)==0
def calc():
  table=Counter()
  reps={}
  for A,B in combinations_with_replacement(combinations_with_replacement(range(3),2),2):
   for C in combinations_with_replacement(range(3),3):
    G=A,B,C
    maps=[p for p in product(*G) if len(set(p))>=2]
    if not any(len(set(p))==3 for p in maps):continue
    profile=[tuple(G[i].count(j) for i in range(3)) for j in range(3)]

    assignments=[]
    for c in profile:
     # each represent singleton, double as 3 for all purposes
     opts=[]
     for z in product(*[range(4) if n==1 else [3] if n else [-1] for n in c]):
      if z.count(0)>2 or z.count(1)>1 or z.count(2)>1 or z[0]==z[1]==0:continue
      opts.append(z)
     assignments.append(opts)
    for T in product(*assignments):
     U=[[p for p in [0,1,2] if T[i].count(p)<1+(p==0)] for i in range(3)]
     for q in maps:
      double=None
      if len(set(q))==2:
       j=next(j for j in q if q.count(j)==2)
       if inc(*(T[j][i] for i in range(3) if q[i]==j)):continue
       double=j
      for j in range(3):
       if not U[j]:continue
       if j not in q:U[j]=[];continue
       if j==double:continue
       U[j]=[a for a in U[j] if inc(a,T[j][q.index(j)])]
     if sum(map(len,U))<2:continue
     if any(not v and (c.count(-1)>1 or c.count(-1)==1 and not inc(*(a for a in c if a>=0))) for c,v in zip(T,U)):continue
     if any(T[j].count(0)==2 and T[k].count(0)==2 and T[j].index(0)==T[k].index(0) for j,k in combinations(range(3),2)):continue
     table[G]+=1
     reps.setdefault(G,[]).append((T,U))
  for G,val in table.items():print(G,val,reps[G][:3])
if __name__=='__main__':calc()
