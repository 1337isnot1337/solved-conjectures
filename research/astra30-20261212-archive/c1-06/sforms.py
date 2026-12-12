from sat1 import *
def forms(n,E):
 R=chain(n,E)
 missing=[(x,y) for x,y in combinations(range(n),2) if y not in R[2][x]|R[3][x]]
 s,H=base(n,E)
 while s.solve():
  m=set(s.get_model())
  a=[(x,y) for x,y in missing if H[x][y] in m]
  s.add_clause([-H[x][y] if H[x][y] in m else H[x][y] for x,y in missing])
  yield a
if __name__=='__main__':
 for n,E in [(17,Xcase(False)),(14,Xcase()[:-3])]:
  a=list(forms(n,E));print(n,len(a),a[:20])
  R=chain(n,E);print('adj possible',[(i,j) for i,j in combinations(range(n),2) if j not in R[2][i]|R[3][i]|R[4][i]])

