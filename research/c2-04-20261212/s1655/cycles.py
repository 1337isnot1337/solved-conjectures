from five import *
def enumcyc(adj,limit=10):
 def rec(path):
  i=path[-1]
  for j in adj[i]:
   if j==path[0] and len(path)>1:
    if path[-1]>=path[1]:yield tuple(path)
   elif j>path[0] and j not in path and len(path)<limit:
    yield from rec(path+[j])
 for v in adj:yield from rec([v])
adj={i:[j for j in range(len(E)) if not set(E[i])&set(E[j])] for i in range(len(E))}
cycles=list(enumcyc(adj))
def vars(cycle):
 for x in I.product(range(2),repeat=len(cycle)):
  edges=[];counts=np.zeros(len(E),int)
  for j,i in enumerate(cycle):
   a=E[cycle[j-1]][1-x[j-1]];b=E[i][x[j]]
   if {a,b}=={0,1}:break
   counts[E.index(tuple(sorted((a,b))))]+=1
  else:
   yield counts
for cycle in cycles:
 w=np.bincount(cycle,minlength=len(E))
 B=np.array(list(vars(cycle)))
 if not linprog(np.zeros(len(B)),A_eq=B.T,b_eq=w).success:print('fails',cycle,[E[i] for i in cycle],len(B))
print('count',len(cycles))
