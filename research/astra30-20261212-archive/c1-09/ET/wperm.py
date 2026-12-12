from examples import *
from orbit import *
S6=[p for p in permutations(colors) if all(ok(p[G12[i][j]],p[G12[j][k]],p[G12[i][k]])for i,j,k in combinations(range(12),3))]
n=12
q={tuple(a[i]for i in range(6)) for p,a,e in sym(3)}
f=[r for r in S6 if min(tuple(a[i]for i in r) for a in q)==r]
Wtypes=[W()]+[[[u[c]for c in row] for row in G12]for u in f]
if __name__=='__main__':
 print('len',len(S6),len(f))
 for u,G in zip(f,Wtypes[1:]):
  print(u,Counter(min(''.join(str(a[y[i]]) for i in e)for p,a,e in sym(3))for i,j,k in combinations(range(n),3)for y in [(G[i][j],G[i][k],G[j][k])]))
