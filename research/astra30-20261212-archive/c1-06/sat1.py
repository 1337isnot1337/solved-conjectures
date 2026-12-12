from itertools import combinations,product
from pysat.solvers import Solver
def path(*args):return list(zip(args,args[1:]))
def chain(n,E):
 V=range(n);N=[set() for x in V]
 for i,j in E:N[i].add(j);N[j].add(i)
 R=[[{i} for i in V],N]
 for k in range(2,6):R.append([set().union(*(N[x] for x in p)) for p in R[-1]])
 return R
def refs(n,E,pairs=None):
 r=chain(n,E)
 return sorted((x,y) for x,y in (pairs if pairs!=None else combinations(range(n),2)) if y not in r[5][x])
def expand(n,E,pairs):
 E=E[:]
 for x,y in pairs:E+=path(x,n,n+1,n+2,n+3,y);n+=4
 return n,E
def base(n,E):
 s=Solver(name='cadical195')
 H=[[1+min(i,j)+max(i,j)*(max(i,j)+1)//2 for j in range(n)] for i in range(n)]
 for x,y in E:
  for i in range(n):s.add_clause([-H[x][i],-H[y][i]])
 for i,N in enumerate(chain(n,E)[2]):
  for j in N:s.add_clause([H[i][j]])
 for (x,y),(u,v) in combinations(E,2):
  if x not in (u,v) and y not in (u,v):s.add_clause([H[x][u],H[x][v],H[y][u],H[y][v]])
 return s,H
def test(n,E,Q=None):
 q=refs(n,E,Q);k,F=expand(n,E,q);s,H=base(k,F)
 print('walks',n,len(q),k,s.solve(),flush=True)
 if not s.solve():
  for p in q[:]:
   a,b=expand(n,E,[v for v in q if v!=p])
   if not base(a,b)[0].solve():q.remove(p)
  print('small',q);return
 R=chain(n,E);may=[(x,y) for x,y in combinations(range(n),2) if y not in R[2][x] and s.solve(assumptions=[H[x][y]])]
 print('additions',may[:38],len(may))
 return s,H,k,F
C=path(0,1,2,3,4,5,6,0)
def arm(i,n):return path(i%7,n,n+1,(i+3)%7)
def Xcase(same=True):
 E=C+arm(0,7)+arm(1,9)+arm(2,11)+path(7,13,11)+[(10,13)]+path(8,14,12)
 if same:E+=[(9,14)]
 else:E+=arm(1,15)+[(15,14)]
 return E
if __name__=='__main__':
 for n,E in [(15,Xcase()),(17,Xcase(False)),(11,C+arm(0,7)+arm(0,9)),(14,Xcase()[:-3])]:
  test(n,E)

