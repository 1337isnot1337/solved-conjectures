from sqsat import *
def test(E,n,non=(),sames=()):
 s,H=base(n,E)
 for l,r in non:
    for i,j in E:
        s.add(Or(Not(H[l][i]),Not(H[r][j])),Or(Not(H[l][j]),Not(H[r][i])))
 for l,r in sames:s.add(H[l][r])
 print('initial',s.check())
 if s.check()!=sat:return
 neigh=[set() for i in range(n)]
 for u,v in E:neigh[u].add(v);neigh[v].add(u)
 T=[(i,j) for i,j in combinations(range(n),2) if not neigh[i]&neigh[j] and s.check(H[i][j])==sat]
 print(T,flush=True)
 augment(s,H,E,T)
 for l,r in non:
    for k,(i,j) in enumerate(T,n):
        for u in (i,j):s.add(Implies(H[i][j],And(Or(Not(H[l][u]),Not(H[r][k])),Or(Not(H[l][k]),Not(H[r][u])))))
 print(n,s.check(),flush=True)
 if s.check()==sat:
    m=s.model();print([t for t in T if is_true(m.eval(H[t[0]][t[1]]))])
if __name__=='__main__':
 E=path(0,1,2,3,4)+path(0,5,6,7,8,4)
 test(E+path(0,9,4),10,[(0,2),(2,4)])
 test(E,9,[(0,2),(2,4)])
