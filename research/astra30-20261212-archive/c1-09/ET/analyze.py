from orbit import *
def rainbow(G,x):
 return len({G[i][j] for i,j in combinations(x,2)})==3
def proper(G):
 return all(rainbow(G,t) for t in combinations(range(len(G)),3))
def embeds(n):
 return {tuple(w6(v[i],v[j]) for j in range(n) for i in range(j))for v in permutations(range(6),n)}
if __name__=='__main__':
 for n in [3,4,5]:
  X=orbits(n) if n<5 else np.fromfile('O5.dat',dtype='uint8').reshape(-1,10)
  Y=embeds(n)
  pats=Counter()
  for u in X:
   w=tuple(map(int,u));G=graph(n,w)
   r=sum(rainbow(G,t)for t in combinations(range(n),3))
   pats[r]+=1
   if proper(G): print(n,''.join(map(str,w)),w in Y)
  print('hist',pats)
