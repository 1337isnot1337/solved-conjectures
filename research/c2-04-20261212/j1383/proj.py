from sat import *
from itertools import combinations
n=3;m=9
def query(t,u,attach,att2):
 E=triples(n)
 for new,co,A in [(m,t,attach),(m+1,u,att2)]:
  for i,j in combinations(range(3*n),2):
   if i//3==j//3:continue
   e=(3*A+co if A>=0 else 9+co)
   if tuple(sorted((e,i,j)))in big:E.add((i,j,new))
 for col in (range(3) if t!=u else [-1]):
  F=E|{(v,m,m+1)for v in range(3+col,m,3) if col>=0}
  w=[tuple(l) for k in range(4) for l in combinations(range(3),k) if good(m+2,F|{(v,m,m+1) for v in l})]
  print(t,u,attach,att2,col,w)
if __name__=='__main__':
 for u in range(3):
  for A in [-1,0]:query(0,u,0,A)
