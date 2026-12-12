from itertools import combinations, product
from z3 import *
def base(n,edges,forbid=()):
    sol=Solver()
    V=range(n)
    v=[[[i==j for j in V] for i in V],[[False]*n for i in V]]
    for i,j in edges:v[1][i][j]=v[1][j][i]=True
    for t in [2,3]:v.append([[any(v[1][i][k] and v[t-1][k][j] for k in V) for j in V] for i in V])
    H=[[BoolVal(True) if i==j else Bool('u%d_%d'%(min(i,j),max(i,j))) for j in V] for i in V]
    for i,j in combinations(V,2):
       if v[2][i][j]:sol.add(H[i][j])
       if v[3][i][j]:sol.add(Not(H[i][j]))
    for i,j in forbid:sol.add(Not(H[i][j]))
    for a,b in edges:
       for j in V:sol.add(Or(Not(H[a][j]),Not(H[b][j])))
    for (a,b),(c,d) in combinations(edges,2):
       sol.add(Or(H[a][c],H[a][d],H[b][c],H[b][d]))
    return sol,H
def path(*args):return list(zip(args,args[1:]))
def run(n,ed,forbid=(),show=0):
    s,H=base(n,ed,forbid);print(n,len(ed),s.check())
    if s.check()==sat and show:
       m=s.model()
       print([tuple(i for i,h in enumerate(row) if is_true(m.eval(h))) for row in H])
    return s,H
if __name__=='__main__':
    run(12,path(0,1,2,3,0)+path(0,4,5,6,7,2)+path(1,8,9,10,11,3),show=1)
def augment(s,H,edges,targets,onlyone=False):
    n=len(H);v=[(a,b,BoolVal(True)) for a,b in edges]
    for x,y in targets:
        k=len(H)
        for i in range(k): H[i].append(Bool('w%d_%d'%(i,k)))
        H.append([H[i][k] for i in range(k)]+[BoolVal(True)])
        # anchored vertex if support
        for z in (x,y):
            for t in range(k+1):
                s.add(Implies(H[x][y],Or(Not(H[t][z]),Not(H[t][k]))))
            for c,d,b in v:
                # using existing edge x-c, enforce reachability
                if z in (c,d):
                    s.add(Implies(And(H[x][y],b),H[k][d if c==z else c]))
                s.add(Implies(And(H[x][y],b),Or(H[k][c],H[k][d],H[z][c],H[z][d])))
            v.append((z,k,H[x][y]))
        for t in range(k):
            if t<n or onlyone:
                for a,b in edges:
                    if t==0:s.add(Or(Not(H[k][a]),Not(H[k][b])))
    return s,H
def one():
  edges=path(0,1,2,3,0)+path(0,4,5,6,7,2)+path(1,8,9,10,11,3)
  s,H=base(12,edges)
  T=list(product(range(4,8),range(8,12)))
  augment(s,H,edges,T)
  print('augmented',s.check(),flush=True)
  if s.check()==sat:
      m=s.model()
      print([p for p in T if is_true(m.eval(H[p[0]][p[1]]))],flush=True)
